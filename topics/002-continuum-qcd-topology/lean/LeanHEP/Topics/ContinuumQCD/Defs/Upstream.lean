import LeanHEP.Topics.ContinuumQCD.Defs.Source
import YM.Massive.Finite.Core
import YM.Massive.Target.Statement

/-! Entry points for finite regulator and conditional continuum work.
The separate proof of Goal in YM.Plata.Massive is outside the routine build. -/

namespace LeanHEP.Topics.ContinuumQCD

private def ref (moduleName declaration : Lean.Name) : LeanSource := {moduleName, declaration}

def inventory : List LeanSource := [
  ref `YM.Massive.Finite.Core ``YM.Massive.Regulator,
  ref `YM.Massive.Finite.Core ``YM.Massive.Regulator.partition,
  ref `YM.Massive.Finite.Core ``YM.Massive.Regulator.Z_real,
  ref `YM.Massive.Finite.Core ``YM.Massive.Regulator.average_one,
  ref `YM.Massive.Target.Tower ``YM.Massive.Run.Actual,
  ref `YM.Massive.Target.Tower ``YM.Massive.Sequence.Path,
  ref `YM.Massive.Target.Euclidean ``YM.Massive.Fields.Scaling,
  ref `YM.Massive.Target.Euclidean ``YM.Massive.Fields.Euclidean,
  ref `YM.Massive.Target.Physics ``YM.Massive.Signals.PCAC,
  ref `YM.Massive.Target.Physics ``YM.Massive.Signals.Masses,
  ref `YM.Massive.Target.Wightman ``YM.Massive.Vacua.Decomposes,
  ref `YM.Massive.Target.Statement ``YM.Massive.TheoryAt,
  ref `YM.Massive.Target.Statement ``YM.Massive.Goal]

run_cmd do
  if let .error msg := checkPin (include_str "../../../../lake-manifest.json") then
    throwError "{msg}"
  for ref in inventory do checkSource ref

end LeanHEP.Topics.ContinuumQCD
