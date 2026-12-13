import LeanChecker

/-!
# Kernel replay of one module

`REPLAY_MODULE=BNT.Main lake env lean scripts/ReplayOne.lean`

Re-checks with the kernel every constant that the named module adds on top of its imports, using
the toolchain's own `replayFromImports` (the function behind `leanchecker`). `scripts/replay.sh`
runs this for every module of the project, one process per module.
-/

open Lean in
#eval show IO Unit from do
  let some name ← IO.getEnv "REPLAY_MODULE"
    | throw <| IO.userError "REPLAY_MODULE is not set"
  initSearchPath (← findSysroot)
  unsafe replayFromImports name.toName
  IO.println s!"replayed {name}"
