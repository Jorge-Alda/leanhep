# Research Topic Report: Continuum QCD, topology and the Strong CP problem

- **Topic ID:** `002-continuum-qcd-topology`
- **Status:** `active`
- **Last Generated:** `2026-12-29T22:56:25Z`

Under which conditions does the vacuum angle affect local observables in massive QCD, and how does the answer depend on the continuum and thermodynamic limits?

## 1. Progress Snapshot

| Metric | Count |
| :--- | :---: |
| Locked Source Papers (InspireHEP / arXiv) | 0 |
| Extracted Equations (`EQ`) | 0 |
| Explicit Physical Assumptions (`ASSUMP`) | 0 |
| Validity Limits (`LIMIT`) | 0 |
| Formal Claims, Definitions & Extensions | 0 |
| Partially Proved Claims | 0 |
| Proved Claims (Pending Audit) | 0 |
| Adversarially Audited / Extended Claims | 0 |
| Micro-Tasks (`Open / Blocked / Pending Audit / Needs Fix / Audited`) | `8 / 4 / 3 / 0 / 0` |

## 2. Locked Literature Sources

_No papers fetched yet. Run `./leanhep-cli lit fetch <arxiv_id> --topic 002-continuum-qcd-topology`._

## 3. Literature-to-Lean Traceability Matrix

_No equations, assumptions, or validity limits recorded yet._

## 4. Micro-Tasks & Partial Checkpoints

| Task ID | Track | Budget | Status | Target Files | Latest Checkpoint Note |
| :--- | :--- | :---: | :--- | :--- | :--- |
| [`R002-01`](tasks/R002-01.yaml) | `review` | `micro` | ⚪ Open | [`R002-01.yaml`](reviews/R002-01.yaml), [`R002_01.lean`](lean/LeanHEP/Topics/ContinuumQCD/Audits/R002_01.lean) | — |
| [`R002-02`](tasks/R002-02.yaml) | `review` | `micro` | ⚪ Open | [`R002-02.yaml`](reviews/R002-02.yaml), [`R002_02.lean`](lean/LeanHEP/Topics/ContinuumQCD/Audits/R002_02.lean) | — |
| [`R002-03`](tasks/R002-03.yaml) | `review` | `micro` | ⚪ Open | [`R002-03.yaml`](reviews/R002-03.yaml), [`R002_03.lean`](lean/LeanHEP/Topics/ContinuumQCD/Audits/R002_03.lean) | — |
| [`T002-01`](tasks/T002-01.yaml) | `extension` | `standard` | 🔍 Pending Adversarial Audit | [`T002_01.lean`](lean/LeanHEP/Topics/ContinuumQCD/Extensions/T002_01.lean) | — |
| [`T002-02`](tasks/T002-02.yaml) | `extension` | `micro` | 🔍 Pending Adversarial Audit | [`T002_02.lean`](lean/LeanHEP/Topics/ContinuumQCD/Extensions/T002_02.lean) | — |
| [`T002-03`](tasks/T002-03.yaml) | `extension` | `standard` | 🔍 Pending Adversarial Audit | [`T002_03.lean`](lean/LeanHEP/Topics/ContinuumQCD/Extensions/T002_03.lean) | — |
| [`T002-04`](tasks/T002-04.yaml) | `extension` | `standard` | 🔒 Blocked (waits for `T002-02`) | [`T002_04.lean`](lean/LeanHEP/Topics/ContinuumQCD/Extensions/T002_04.lean) | — |
| [`T002-05`](tasks/T002-05.yaml) | `extension` | `deep` | ⚪ Open | [`T002_05.lean`](lean/LeanHEP/Topics/ContinuumQCD/Extensions/T002_05.lean) | — |
| [`T002-06`](tasks/T002-06.yaml) | `extension` | `standard` | ⚪ Open | [`T002_06.lean`](lean/LeanHEP/Topics/ContinuumQCD/Extensions/T002_06.lean) | — |
| [`T002-07`](tasks/T002-07.yaml) | `extension` | `deep` | ⚪ Open | [`T002_07.lean`](lean/LeanHEP/Topics/ContinuumQCD/Extensions/T002_07.lean) | — |
| [`T002-08`](tasks/T002-08.yaml) | `extension` | `standard` | ⚪ Open | [`T002_08.lean`](lean/LeanHEP/Topics/ContinuumQCD/Extensions/T002_08.lean) | — |
| [`T002-09`](tasks/T002-09.yaml) | `extension` | `standard` | ⚪ Open | [`T002_09.lean`](lean/LeanHEP/Topics/ContinuumQCD/Extensions/T002_09.lean) | — |
| [`T002-10`](tasks/T002-10.yaml) | `extension` | `deep` | 🔒 Blocked (waits for `T002-02`) | [`T002_10.lean`](lean/LeanHEP/Topics/ContinuumQCD/Extensions/T002_10.lean) | — |
| [`T002-11`](tasks/T002-11.yaml) | `extension` | `deep` | 🔒 Blocked (waits for `T002-10`) | [`T002_11.lean`](lean/LeanHEP/Topics/ContinuumQCD/Extensions/T002_11.lean) | — |
| [`T002-12`](tasks/T002-12.yaml) | `extension` | `deep` | 🔒 Blocked (waits for `T002-10`, `T002-11`) | [`T002_12.lean`](lean/LeanHEP/Topics/ContinuumQCD/Extensions/T002_12.lean) | — |

## 5. Independent Adversarial Reviews

_No adversarial reviews merged yet. Claim an open `R...` review task to audit a submitted contribution!_

## 6. Discovered Paper Anomalies & Follow-Up Proposals

_No paper-level anomalies proposed yet. Run `./leanhep-cli audit lint --topic 002-continuum-qcd-topology` or `./leanhep-cli audit fuzz` to probe precondition failure loci (even on already-certified tasks!)._

## 7. Recent Signed Contributions

| Timestamp | Task | Track | Status | Contributor | Model (`Effort`) | Summary |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `2026-12-29T22:20:07Z` | `T002-01` | `extension` | `complete` | @Jorge-Alda | `gemini-4-neon` (`xhigh`) | Characterized the threshold quantifiers and witness dependence of YM.Massive.Goal and YM.Massive.TheoryAt in T002_01.lean (treating Goal strictly as an explicit hypothesis): proved that for every abstract predicate P : R -> R -> Prop, PointwiseEventually P is equivalent to FinsetSharedEventually P (shared thresholds across every finite set of positive tolerances, also at least any lower bound c, beta_0 >= c) and is implied by UniformEventually P, whereas the converse fails in general (explicit counterexample on (0, infty)), and PointwiseEventually P does not in general imply a shared threshold on [1, 2] (explicit counterexample) or on any infinite subset E : Set R (existential counterexample via Set.Infinite.natEmbedding); instantiated the equivalence and witness Skolemization to YM.Massive.Goal / TheoryWitness (exposing all ten (beta, eps)-dependent witnesses), proved abstract beta- and eps-dependence obstructions for existential witnesses, and verified all 27 cited YM.Massive declarations via checkSource. |
| `2026-12-29T21:13:52Z` | `T002-03` | `extension` | `complete` | @arossia94 | `gpt-6.2-astra` (`ultra`) | For a finite six-flavor regulator whose bare masses agree within three pairs, the determinant product at each link configuration is the square of the product of three representatives. The gauge rate is nonnegative and vanishes exactly when a representative factor vanishes. The real part of the finite partition function is nonnegative. An abstract six-tuple of real factors can have a negative product. |
| `2026-12-29T21:04:46Z` | `T002-02` | `extension` | `complete` | @Jorge-Alda | `gemini-4-neon` (`xhigh`) | Characterized normalization of YM.Massive.Regulator.average on a general finite regulator R : Regulator n F in T002_02.lean: proved R.average 1 = 1 <-> R.Z != 0 (equivalently R.raw 1 != 0 and, via R.Z_real, R.Z.re != 0, with either sign of R.Z.re sufficient), and in the exceptional case R.Z = 0 (equivalently R.average 1 != 1 or R.average 1 = 0) proved under Lean's total inverse (0^-1 = 0) that R.average = 0 and R.average x = 0 for all insertions x : Insertion n F, with LeanProvenance checked via checkSource. |
