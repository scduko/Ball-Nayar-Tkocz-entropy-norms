#!/usr/bin/env python3
"""Check README.md and docs/*.md against the Lean source.

Four checks, all on the text of the repository (no Lean needed):

1. Every `theorem`/`lemma`/`def`/`structure` displayed in a ```lean block is compared with the
   declaration of that full name under BNT/: the signature up to `:=`, and for a `def` the body,
   must agree up to whitespace. Implicit `{…}` and instance `[…]` binders may be omitted in the
   documentation. A block may open with `namespace N` and `variable (h : T)`, as the source does.
2. Every name in backticks that looks like a declaration of the project must exist in the source.
3. Every file or directory named in backticks must exist, and every `.lean` file under BNT/ must
   be covered by the table in docs/paper-to-lean.md. Relative Markdown links and section anchors
   must resolve.
4. Every name in scripts/targets.txt must be a declaration of the project, and every theorem
   displayed in the documentation must be listed there.

Usage: python3 scripts/check_docs.py [ROOT]      (exit status 1 if anything fails)
"""
import pathlib
import re
import sys
import unicodedata
from urllib.parse import unquote, urlsplit

ROOT = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else \
    pathlib.Path(__file__).resolve().parent.parent

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?((?:private |protected |noncomputable )*)"
    r"(theorem|lemma|def|structure|abbrev)\s+(\S+)(.*)$"
)
OPEN, CLOSE = "([{⟨", ")]}⟩"

# Names in backticks that are not declarations of this project: Lean and Mathlib names, TauCeti
# names, tactic and command names, and words of the documentation's own notation.
NOT_OURS = {
    "sorry", "admit", "axiom", "native_decide", "sorryAx", "propext", "Classical.choice",
    "nanoda_bin", "leanchecker-paranoid",
    "Quot.sound", "Real.negMulLog", "eLpNorm", "rnDeriv", "variable", "namespace", "theorem",
    "lemma", "structure", "leanchecker", "leanexport", "nanoda", "lake", "main", "Mathlib",
    "TauCeti", "LeanChecker", "replayFromImports", "lean-toolchain",
    "formal-papers", "Submodule.lintegral_eq_lintegral_lintegral_add",
    "Bornology.IsBounded.volume_hyperplaneSection_lt_top", "EuclideanSpace", "collectAxioms",
}


def norm(text):
    return " ".join(text.split())


def strip_comments(lines):
    """Blank out block comments and line comments, keeping the line structure."""
    out, depth = [], 0
    for line in lines:
        res, i = "", 0
        while i < len(line):
            two = line[i:i + 2]
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/" and depth:
                depth -= 1
                i += 2
            elif depth:
                i += 1
            elif two == "--":
                break
            else:
                res += line[i]
                i += 1
        out.append(res.rstrip())
    return out


def signature_parts(text):
    """Split the leading binders from the return type or structure fields."""
    rest = text.strip()
    binders = []
    while rest and rest[0] in "([{":
        depth = 0
        for i, ch in enumerate(rest):
            depth += (ch in OPEN) - (ch in CLOSE)
            if depth == 0:
                break
        else:
            break
        binders.append(norm(rest[:i + 1]))
        rest = rest[i + 1:].lstrip()
    return binders, norm(rest)


def matches_signature(displayed, source):
    """Only a source implicit or instance binder may be skipped."""
    shown, result = signature_parts(displayed)
    binders, actual_result = signature_parts(source)
    if result != actual_result:
        return False
    i = 0
    for binder in binders:
        if i < len(shown) and shown[i] == binder:
            i += 1
        elif binder[0] not in "{[":
            return False
    return i == len(shown)


def split_sig(kind, text):
    """Return (signature, body) of a declaration, given its text after the name."""
    if kind == "structure":
        return text, ""
    depth = 0
    for i, ch in enumerate(text):
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            return text[:i], text[i + 2:]
    return text, ""


def source_decls():
    """Map full name -> list of (kind, signature, body, path, line, explicit variables)."""
    decls = {}
    files = [ROOT / "BNT.lean"] + sorted((ROOT / "BNT").rglob("*.lean"))
    for path in files:
        lines = strip_comments(path.read_text().split("\n"))
        stack, variables, i = [], [], 0
        while i < len(lines):
            line = lines[i]
            m = re.match(r"^namespace\s+(\S+)", line)
            if m:
                stack.append(("ns", m.group(1), len(variables)))
            m = re.match(r"^(?:noncomputable\s+)?section\b\s*(\S*)", line)
            if m:
                stack.append(("sec", m.group(1), len(variables)))
            if re.match(r"^end\b", line) and stack:
                del variables[stack.pop()[2]:]
            m = re.match(r"^variable\s+(.*)$", line)
            if m:
                variables.append(norm(m.group(1)))
            d = DECL.match(line)
            if d:
                kind, name, rest = d.group(2), d.group(3), d.group(4)
                block, j = [rest], i + 1
                while j < len(lines) and lines[j].strip() != "" and not DECL.match(lines[j]) \
                        and not re.match(r"^(namespace|end|section|variable|open|include|omit)\b",
                                         lines[j]):
                    block.append(lines[j])
                    j += 1
                ns = ".".join(n for k, n, _ in stack if k == "ns")
                full = name[len("_root_."):] if name.startswith("_root_.") else \
                    (ns + "." + name if ns else name)
                sig, body = split_sig(kind, "\n".join(block))
                decls.setdefault(full, []).append(
                    (kind, sig, body, path, i + 1, " ".join(variables)))
            i += 1
    return decls


def doc_files():
    return [ROOT / "README.md"] + sorted((ROOT / "docs").glob("*.md"))


def displayed_decls(path):
    """Declarations displayed in the ```lean blocks of a Markdown file."""
    out = []
    lines = path.read_text().split("\n")
    in_lean, ns, variables, i = False, "", [], 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("```"):
            in_lean, ns, variables = line.strip() == "```lean", "", []
            i += 1
            continue
        if in_lean:
            m = re.match(r"^namespace\s+(\S+)", line)
            if m:
                ns = m.group(1)
            m = re.match(r"^variable\s+(.*)$", line)
            if m:
                variables.append(norm(m.group(1)))
            d = DECL.match(line)
            if d:
                kind, name, rest = d.group(2), d.group(3), d.group(4)
                block, j = [rest], i + 1
                while j < len(lines) and not lines[j].startswith("```") \
                        and lines[j].strip() != "" and not DECL.match(lines[j]) \
                        and not lines[j].lstrip().startswith("--"):
                    block.append(lines[j])
                    j += 1
                full = name if (name.startswith("BNT.") or not ns) else ns + "." + name
                sig, body = split_sig(kind, "\n".join(strip_comments(block)))
                out.append((full, kind, sig, body, i + 1, list(variables)))
        i += 1
    return out


def check_statements(src):
    bad = total = 0
    for path in doc_files():
        rel = path.relative_to(ROOT)
        for full, kind, sig, body, line, variables in displayed_decls(path):
            total += 1
            cands = src.get(full)
            if not cands:
                print(f"{rel}:{line}: {full}: no such declaration in the source")
                bad += 1
                continue
            ok = False
            for skind, ssig, sbody, spath, sline, svars in cands:
                if kind != skind or not matches_signature(sig, ssig):
                    continue
                if kind in ("def", "abbrev") and body.strip() and norm(body) != norm(sbody):
                    continue
                if any(v not in svars for v in variables):
                    continue
                ok = True
            if not ok:
                skind, ssig, sbody, spath, sline, svars = cands[0]
                print(f"{rel}:{line}: {full} differs from {spath.relative_to(ROOT)}:{sline}")
                print(f"  shown:  {norm(sig)}" + (f" := {norm(body)}" if body.strip() else ""))
                print(f"  source: {norm(ssig)}" +
                      (f" := {norm(sbody)}" if kind != "theorem" else ""))
                if variables:
                    print(f"  shown variables:  {variables}")
                    print(f"  source variables: {svars}")
                bad += 1
    print(f"statements: {total} displayed, {bad} mismatches")
    return bad


def backticked(path):
    """(line number, text) of every inline code span outside fenced blocks."""
    fenced = False
    for n, line in enumerate(path.read_text().split("\n"), 1):
        if line.startswith("```"):
            fenced = not fenced
            continue
        if not fenced:
            for m in re.finditer(r"`([^`]+)`", line):
                yield n, m.group(1)


def check_names(src):
    known = set()
    for full in src:
        parts = full.split(".")
        for k in range(len(parts)):
            known.add(".".join(parts[k:]))        # the name, with or without its namespaces
            known.add(".".join(parts[:k + 1]))    # the namespaces themselves
            known.add(parts[k])
    ident = re.compile(r"^[A-Za-z_][A-Za-z0-9_'₀-₉]*(\.[A-Za-z_][A-Za-z0-9_'₀-₉]*)*$")
    bad = total = 0
    for path in doc_files():
        for n, tok in backticked(path):
            tok = tok.strip()
            if not ident.match(tok) or tok in NOT_OURS or tok.startswith("TauCeti."):
                continue
            if re.search(r"\.(lean|md|py|sh|txt|toml)$", tok):      # a file name
                continue
            if re.match(r"^[A-Za-z]_[A-Za-z0-9]{1,2}'*$", tok):       # notation such as N_q
                continue
            # a project declaration has an underscore, a dot or an inner capital in its name
            if not ("_" in tok or "." in tok or re.search(r"[a-z][A-Z]", tok)):
                continue
            total += 1
            if tok not in known:
                print(f"{path.relative_to(ROOT)}:{n}: `{tok}` is not a declaration of the project")
                bad += 1
    print(f"names: {total} references checked, {bad} unknown")
    return bad


def markdown_lines(path):
    """Return prose lines, leaving out fenced examples."""
    fence = None
    for line_no, line in enumerate(path.read_text().splitlines(), 1):
        marker = re.match(r"^ {0,3}(`{3,}|~{3,})", line)
        if marker and fence is None:
            fence = marker[1]
        elif fence and line.strip().startswith(fence) and not line.strip().strip(fence[0]):
            fence = None
        elif fence is None:
            yield line_no, line


def heading_ids(path):
    ids = set()
    for _, line in markdown_lines(path):
        heading = re.match(r"^#{1,6}\s+(.+?)\s*#*\s*$", line)
        if heading:
            slug = "".join(ch for ch in heading[1].lower() if ch in "-_ " or
                           unicodedata.category(ch)[0] in "LNM").replace(" ", "-")
            anchor = slug
            i = 0
            while anchor in ids:
                i += 1
                anchor = f"{slug}-{i}"
            ids.add(anchor)
    return ids


def check_links():
    anchors = {}
    bad = 0
    for doc in doc_files():
        for line_no, line in markdown_lines(doc):
            for match in re.finditer(r"\]\(([^()\s]*)\)", line):
                target = urlsplit(match[1])
                if target.scheme or target.netloc:
                    continue
                path = (doc.parent / unquote(target.path)).resolve() if target.path else doc
                problem = None
                if not path.exists():
                    problem = "missing link target"
                elif target.fragment and path.suffix.lower() == ".md":
                    if path not in anchors:
                        anchors[path] = heading_ids(path)
                    if unquote(target.fragment) not in anchors[path]:
                        problem = "unknown heading"
                if problem:
                    print(f"{doc.relative_to(ROOT)}:{line_no}: {problem}: {match[1]}")
                    bad += 1
    print(f"links: {bad} broken")
    return bad


def check_files():
    bad = 0
    named = set()
    for path in doc_files():
        for n, tok in backticked(path):
            tok = tok.strip()
            if not re.match(r"^[A-Za-z0-9_./-]+$", tok) or not (
                    tok.endswith((".lean", ".md", ".py", ".sh", ".txt", ".toml")) or
                    tok.endswith("/")):
                continue
            where = [ROOT / tok, ROOT / "BNT" / tok, path.parent / tok]
            if not any(w.exists() for w in where):
                print(f"{path.relative_to(ROOT)}:{n}: `{tok}` does not exist")
                bad += 1
            if path.name == "paper-to-lean.md":
                named.add(tok)
    uncovered = []
    for f in sorted((ROOT / "BNT").rglob("*.lean")):
        rel = f.relative_to(ROOT / "BNT").as_posix()
        dirs = [rel[:i + 1] for i, ch in enumerate(rel) if ch == "/"]
        if rel not in named and not any(d in named for d in dirs):
            uncovered.append(rel)
    for rel in uncovered:
        print(f"docs/paper-to-lean.md: no table row covers BNT/{rel}")
    print(f"files: {bad} missing, {len(uncovered)} not covered by the table")
    return bad + len(uncovered)


def check_targets(src):
    """scripts/targets.txt names existing theorems and contains every displayed theorem."""
    path = ROOT / "scripts" / "targets.txt"
    targets = [l.strip() for l in path.read_text().split("\n")
               if l.strip() and not l.startswith("#")]
    bad = 0
    for t in targets:
        if t not in src:
            print(f"scripts/targets.txt: {t} is not a declaration of the project")
            bad += 1
    for doc in doc_files():
        for full, kind, _, _, line, _ in displayed_decls(doc):
            if kind in ("theorem", "lemma") and full not in targets:
                print(f"{doc.relative_to(ROOT)}:{line}: {full} is not in scripts/targets.txt")
                bad += 1
    print(f"targets: {len(targets)} listed, {bad} problems")
    return bad


def main():
    src = source_decls()
    failures = check_statements(src) + check_names(src) + check_files() + check_links() + check_targets(src)
    print("OK" if failures == 0 else f"FAILED: {failures} problems")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
