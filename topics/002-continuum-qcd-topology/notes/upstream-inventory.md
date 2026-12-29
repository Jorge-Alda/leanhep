# What the upstream declarations supply

[Source tree][src] at `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`,
package `bootstrap_B`, subdirectory `proof`. The external repository retains its
[attribution and license notices][notice]. Lake fetches it as a dependency.

[Upstream.lean](../lean/LeanHEP/Topics/ContinuumQCD/Defs/Upstream.lean) checks
13 entry points under `YM.Massive`. The table also names fields and supporting
definitions to inspect when using them. A structure describes data or hypotheses.
An inhabitant must be provided separately.

| Source | Available input | Boundary for a downstream argument |
| --- | --- | --- |
| [Finite/Core.lean][core] | `Regulator` has coupling β, seam location t and real flavor masses. `partition` relates Z to the gauge integral. `Z_real` gives reality. `average_one` assumes Z ≠ 0. | The seam is not a vacuum angle. Reality alone allows zero and either sign. Division in Lean is total, so retain the nonzero condition. |
| [Target/Tower.lean][tower] | `Run.Actual.normal` supplies positivity along the run. `Sequence.Path` includes normalized runs, increasing levels, growing radii and spacing tending to zero from above. | Identify the terminal density before transferring normalization. One index controls the joint path. Neither order of independent limits follows from that fact alone. |
| [Target/Euclidean.lean][eu] | `Fields.Scaling.uniform` concerns compact sets of distinct points. `Fields.Euclidean` includes reflection positivity with placement restrictions. | A coincident insertion or an integral through a collision requires additional control or a contact prescription. |
| [Target/Physics.lean][physics] | `Signals.Masses` constrains the fitted masses. `Signals.PCAC.pairs` requires distinct flavors. Compare `Pair.trueA` and `Pair.pcac` using the definition of `renP`. | This is a non-singlet identity. The stress Ward identities do not supply a singlet anomaly coefficient. |
| [Target/Wightman.lean][vac] | `Vacua.Decomposes` relates separated moments to a vacuum integral, gives almost-everywhere properties and singles out a successful component. | An average alone does not determine the value in each component or ensure uniqueness. |
| [Target/Statement.lean][statement] | `TheoryAt β ε` bundles existential witnesses satisfying the trajectory, calibration, field, continuation and vacuum requirements. `Goal` says `∀ ε : ℝ, 0 < ε → ∀ᶠ β in atTop, TheoryAt β ε`. | The threshold can depend on ε. The witnesses can depend on both parameters. Any uniform choice needs justification. |

## Verification boundary

The normal build compiles the dependencies of the finite core and target
statement. [Source.lean](../lean/LeanHEP/Topics/ContinuumQCD/Defs/Source.lean)
checks the Lake manifest URL, revision and subdirectory. For each inventory
entry it checks the citation, declaration owner and transitive axiom dependencies
against `propext`, `Classical.choice` and `Quot.sound`. This checks the definition
of `Goal`. It does not construct its proof or validate the physical interpretation.

The upstream [verification report][verification] describes a separate check
of the full archive. See also the [assessment][assessment]. To explicitly
build the [closing theorem][close] and check its type on a machine provisioned
for the full development, run the following from this topic's `lean/` directory.
This much larger build is optional and outside routine CI.

```sh
lake build YM.Plata.Massive
lake env lean --stdin <<'LEAN'
import YM.Plata.Massive
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
open LeanHEP.Topics.ContinuumQCD
example : YM.Massive.Goal := YM.Massive.interacting_six
#print axioms YM.Massive.interacting_six
run_cmd do
  checkSource { moduleName := `YM.Plata.Massive,
                declaration := ``YM.Massive.interacting_six }
LEAN
```

[src]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/tree/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM
[notice]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/NOTICE
[core]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean#L25-L91
[tower]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Tower.lean#L103-L209
[eu]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Euclidean.lean#L110-L160
[physics]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Physics.lean#L73-L177
[vac]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Wightman.lean#L136-L150
[statement]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Statement.lean#L39-L58
[close]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Plata/Massive.lean#L29
[verification]: https://github.com/yang-mills-group/QCD/blob/main/VERIFICATION.md
[assessment]: https://github.com/yang-mills-group/QCD/blob/main/docs/assessment-1.tex

## Local launch benchmark

One x86-64 macOS run used Lean 4.32.0 with `LEAN_NUM_THREADS=3` for the
builds. With the Git checkouts already present, the targeted Mathlib cache
download and decompression took 133 seconds for 3,187 files. Each subsequent
step reused the preceding step's artifacts.

| Step | Elapsed |
| --- | ---: |
| Shared regime definitions and source checker | 39 s |
| Finite core | 146 s |
| Continuum target statement | 783 s |
| Topic library and inventory checks | 46 s |
| Repeat CLI verification with `--require-latex-source --forbid-sorry` | 11.76 s |

The build produced 217 upstream YM modules and used 529 MiB for the upstream
build directory. CI caches that directory separately by platform and package
pins. A cache miss, a new import or a toolchain change can increase runtime.
These measurements exclude the full closing theorem and do not predict
GitHub runner times.
