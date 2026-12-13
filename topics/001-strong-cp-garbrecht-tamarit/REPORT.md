# Research Topic Report: Strong CP Problem: Order of Limits & Canonical Quantization (Ai, Garbrecht, Tamarit)

- **Topic ID:** `001-strong-cp-garbrecht-tamarit`
- **Status:** `active`
- **Last Generated:** `2026-12-13T09:43:11Z`

Formalizing, auditing, and testing the claims by Wen-Yuan Ai, Björn Garbrecht, and Carlos

## 1. Progress Snapshot

| Metric | Count |
| :--- | :---: |
| Locked Source Papers (InspireHEP / arXiv) | 4 |
| Extracted Equations (`EQ`) | 2 |
| Explicit Physical Assumptions (`ASSUMP`) | 1 |
| Validity Limits (`LIMIT`) | 1 |
| Formal Claims, Definitions & Extensions | 0 |
| Kernel-Verified / Extended Claims | 0 |
| Micro-Tasks (`Open / Checkpointed / Completed`) | `13 / 0 / 0` |

## 2. Locked Literature Sources

| Inspire Key | arXiv Version | Title | Citations |
| :--- | :--- | :--- | :---: |
| [`Ai:2022htq`](https://inspirehep.net/literature/2089044) | [`2205.15093v1`](https://arxiv.org/abs/2205.15093v1) | The limits of the strong $CP$ problem | 16 |
| [`Ai:2024cnp`](https://inspirehep.net/literature/2780689) | [`2404.16026v2`](https://arxiv.org/abs/2404.16026v2) | CP Conservation in the Strong Interactions | 25 |
| [`Ai:2024vfa`](https://inspirehep.net/literature/2764019) | [`2403.00747v1`](https://arxiv.org/abs/2403.00747v1) | The QCD theta-parameter in canonical quantization | 17 |
| [`Ai:2025quf`](https://inspirehep.net/literature/3080491) | [`2511.04216v1`](https://arxiv.org/abs/2511.04216v1) | Reply to "Clearing up the Strong $CP$ problem" | 9 |

## 3. Literature-to-Lean Traceability Matrix

| ID | Kind | Paper & LaTeX Line | Assumptions & Limits | Lean Code | Status | Signed By |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `Ai:2022htq#LIMIT-01` | `validity_limit` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L95-L99`)](literature/Ai_2022htq/claims.yaml) | — | — | 📄 Extracted | @? (`?`, `?`) |
| `Ai:2024cnp#EQ-01` | `equation` | [Ai:2024cnp (`cpconservation.tex:L154-L160`)](literature/Ai_2024cnp/claims.yaml) | — | — | 📄 Extracted | @? (`?`, `?`) |
| `Ai:2024vfa#ASSUMP-01` | `assumption` | [Ai:2024vfa (`torus.tex:L756-L762`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @? (`?`, `?`) |
| `Ai:2025quf#EQ-01` | `equation` | [Ai:2025quf (`clearingcomment.tex:L150-L153`)](literature/Ai_2025quf/claims.yaml) | — | — | 📄 Extracted | @? (`?`, `?`) |

## 4. Micro-Tasks & Partial Checkpoints

| Task ID | Track | Budget | Status | Target Files | Latest Checkpoint Note |
| :--- | :--- | :---: | :--- | :--- | :--- |
| [`T001-01`](tasks/T001-01.yaml) | `literature` | `micro` | ⚪ Open | [`claims.yaml`](literature/Ai_2022htq/claims.yaml) | — |
| [`T001-02`](tasks/T001-02.yaml) | `literature` | `micro` | ⚪ Open | [`claims.yaml`](literature/Ai_2024vfa/claims.yaml) | — |
| [`T001-03`](tasks/T001-03.yaml) | `literature` | `standard` | ⚪ Open | [`claims.yaml`](literature/Ai_2024cnp/claims.yaml) | — |
| [`T001-04`](tasks/T001-04.yaml) | `literature` | `micro` | ⚪ Open | [`claims.yaml`](literature/Ai_2024cnp/claims.yaml), [`claims.yaml`](literature/Ai_2025quf/claims.yaml) | — |
| [`T001-05`](tasks/T001-05.yaml) | `statement` | `micro` | ⚪ Open | [`SubvolumeConvolution.lean`](../../LeanHEP/Topics/StrongCP/Claims/SubvolumeConvolution.lean) | — |
| [`T001-06`](tasks/T001-06.yaml) | `statement` | `standard` | ⚪ Open | [`PhysicalParityEigenstates.lean`](../../LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean) | — |
| [`T001-07`](tasks/T001-07.yaml) | `proof` | `micro` | ⚪ Open | [`OrderOfLimits.lean`](../../LeanHEP/Topics/StrongCP/Claims/OrderOfLimits.lean) | — |
| [`T001-08`](tasks/T001-08.yaml) | `proof` | `standard` | ⚪ Open | [`OrderOfLimits.lean`](../../LeanHEP/Topics/StrongCP/Claims/OrderOfLimits.lean) | — |
| [`T001-09`](tasks/T001-09.yaml) | `proof` | `micro` | ⚪ Open | [`OrderOfLimits.lean`](../../LeanHEP/Topics/StrongCP/Claims/OrderOfLimits.lean) | — |
| [`T001-10`](tasks/T001-10.yaml) | `proof` | `micro` | ⚪ Open | [`RotorAndChiralEFT.lean`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean) | — |
| [`T001-11`](tasks/T001-11.yaml) | `proof` | `micro` | ⚪ Open | [`RotorAndChiralEFT.lean`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean) | — |
| [`T001-12`](tasks/T001-12.yaml) | `extension` | `micro` | ⚪ Open | [`RotorAndChiralEFT.lean`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean) | — |
| [`T001-13`](tasks/T001-13.yaml) | `extension` | `standard` | ⚪ Open | [`LimitNoncommutativityModel.lean`](../../LeanHEP/Topics/StrongCP/Extensions/LimitNoncommutativityModel.lean) | — |

## 5. Recent Signed Contributions

_No contributions merged for this topic yet._
