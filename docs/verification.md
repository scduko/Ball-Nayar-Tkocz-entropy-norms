# Verifying the formalization

GitHub Actions builds each commit pushed to `main` and records the axiom audit, kernel replay,
independent type check, and SHA-256 digest of the exported proofs.
[Verification runs](https://github.com/scduko/Ball-Nayar-Tkocz-entropy-norms/actions/workflows/verify-release.yml)

## Reproduce a run

With Git, elan, Bash, and Python 3 installed, clone the repository and select the commit shown
in the run. Lake uses the Lean version in `lean-toolchain` and the dependencies in `lake-manifest.json`.

```sh
git clone --branch main https://github.com/scduko/Ball-Nayar-Tkocz-entropy-norms.git
cd Ball-Nayar-Tkocz-entropy-norms
git rev-parse HEAD
```

To check an earlier run, use `git checkout --detach <commit>` in this clone. Run the following commands from the repository root.

```sh
python3 scripts/check_sources.py
python3 scripts/test_check_docs.py
python3 scripts/check_docs.py
lake exe cache get
lake build BNT
lake env lean scripts/AxiomAudit.lean
bash scripts/replay.sh
bash scripts/export_check.sh
sha256sum .lake/build/export/targets.ndjson
```

## What the checks establish

- **Source and documentation.** The scripts scan the Lean files for proof placeholders, native
  decision shortcuts, and axiom declarations. They compare the theorem statements displayed in
  the guides with the source and check relative links and theorem names.
- **Axioms and coverage.** The audit checks a restatement of the Shannon inequality with its
  density hypotheses written out. It checks that `import BNT` reaches every project module and
  that each declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- **Kernel replay.** Lean rechecks the project declarations against their compiled imports,
  starting a separate process for each module.
- **Independent type checking.** `leanexport` exports the [selected results](../scripts/targets.txt)
  and the declarations they depend on. The Rust checker `nanoda_bin` checks this export with
  the same three permitted axioms. Both programs run under `lake env`.

The [paper-to-Lean guide](paper-to-lean.md) maps the preprint to the proofs.
The [statements and scope](statements-and-scope.md#scope) describe the hypotheses and endpoints.
