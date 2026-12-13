# Research Topic Report: Strong CP Problem: Order of Limits & Canonical Quantization (Ai, Garbrecht, Tamarit)

- **Topic ID:** `001-strong-cp-garbrecht-tamarit`
- **Status:** `active`
- **Last Generated:** `2026-12-13T11:44:21Z`

Formalizing, auditing, and testing the claims by Wen-Yuan Ai, Björn Garbrecht, and Carlos Tamarit (arXiv:2205.15093, 2403.00747, 2404.16026, 2511.04216) on topological sector summation, infinite-volume limits, cluster decomposition, and canonical quantization in QCD.

## 1. Progress Snapshot

| Metric | Count |
| :--- | :---: |
| Locked Source Papers (InspireHEP / arXiv) | 4 |
| Extracted Equations (`EQ`) | 9 |
| Explicit Physical Assumptions (`ASSUMP`) | 4 |
| Validity Limits (`LIMIT`) | 1 |
| Formal Claims, Definitions & Extensions | 2 |
| Kernel-Verified / Extended Claims | 4 |
| Micro-Tasks (`Open / Checkpointed / Completed`) | `12 / 0 / 1` |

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
| `Ai:2022htq#LIMIT-01` | `validity_limit` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L95-L99`)](literature/Ai_2022htq/claims.yaml) | — | — | 📄 Extracted | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2022htq#ASSUMP-01` | `assumption` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L130-L132`)](literature/Ai_2022htq/claims.yaml) | — | — | 📄 Extracted | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2022htq#ASSUMP-02` | `assumption` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L158-L158`)](literature/Ai_2022htq/claims.yaml) | — | [`UniformSectorRatioAsymptotic`](../../LeanHEP/Topics/StrongCP/Defs/SectorPartition.lean#L73) | 🔵 Formal Statement | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2022htq#EQ-01` | `equation` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L135-L137`)](literature/Ai_2022htq/claims.yaml) | `Ai:2022htq#LIMIT-01` | [`PhaseFactorizedSectorModel`](../../LeanHEP/Topics/StrongCP/Defs/SectorPartition.lean#L31)<br>[`single_sector_phase_cancels`](../../LeanHEP/Topics/StrongCP/Claims/OrderOfLimits.lean#L28) | 🔵 Formal Statement | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2022htq#EQ-02` | `equation` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L147-L149`)](literature/Ai_2022htq/claims.yaml) | `Ai:2022htq#ASSUMP-01`, `Ai:2022htq#LIMIT-01` | — | 📄 Extracted | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2022htq#EQ-03` | `equation` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L151-L157`)](literature/Ai_2022htq/claims.yaml) | `Ai:2022htq#ASSUMP-01`, `Ai:2022htq#ASSUMP-02`, `Ai:2022htq#LIMIT-01` | [`fixed_cutoff_infinite_volume_theta_independent`](../../LeanHEP/Topics/StrongCP/Claims/OrderOfLimits.lean#L46) | 🔵 Formal Statement | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2024cnp#EQ-01` | `equation` | [Ai:2024cnp (`cpconservation.tex:L154-L160`)](literature/Ai_2024cnp/claims.yaml) | — | — | 📄 Extracted | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2024cnp#EQ-02` | `equation` | [Ai:2024cnp (`cpconservation.tex:L173-L182`)](literature/Ai_2024cnp/claims.yaml) | — | — | 📄 Extracted | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2024cnp#CLAIM-01` | `claim` | [Ai:2024cnp (`cpconservation.tex:L190-L201`)](literature/Ai_2024cnp/claims.yaml) | — | [`winding_density_iterated_limit_zero`](../../LeanHEP/Topics/StrongCP/Claims/OrderOfLimits.lean#L64) | 🔵 Formal Statement | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2024vfa#ASSUMP-01` | `assumption` | [Ai:2024vfa (`torus.tex:L756-L762`)](literature/Ai_2024vfa/claims.yaml) | — | [`CanonicalGaugeParityData`](../../LeanHEP/Topics/StrongCP/Defs/CanonicalParity.lean#L26) | ✅ Verified Proof | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2024vfa#ASSUMP-02` | `assumption` | [Ai:2024vfa (`torus.tex:L770-L772`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-01` | [`CanonicalGaugeParityData`](../../LeanHEP/Topics/StrongCP/Defs/CanonicalParity.lean#L26) | ✅ Verified Proof | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2024vfa#DEF-01` | `definition` | [Ai:2024vfa (`torus.tex:L774-L776`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-01`, `Ai:2024vfa#ASSUMP-02` | [`hiddenParityOp`](../../LeanHEP/Topics/StrongCP/Defs/CanonicalParity.lean#L47) | ✅ Verified Proof | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2024vfa#EQ-01` | `equation` | [Ai:2024vfa (`torus.tex:L798-L800`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-01`, `Ai:2024vfa#ASSUMP-02` | [`hiddenParityOp_sq`](../../LeanHEP/Topics/StrongCP/Defs/CanonicalParity.lean#L69) | ✅ Verified Proof | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2025quf#EQ-01` | `equation` | [Ai:2025quf (`clearingcomment.tex:L150-L153`)](literature/Ai_2025quf/claims.yaml) | — | [`rotor_correlator_limit_first_susceptibility_pos`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean#L71) | 🔵 Formal Statement | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2025quf#EQ-02` | `equation` | [Ai:2025quf (`clearingcomment.tex:L161-L164`)](literature/Ai_2025quf/claims.yaml) | — | [`rotor_finite_beta_integral_eq_and_tendsto_zero`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean#L48) | 🔵 Formal Statement | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2025quf#EQ-03` | `equation` | [Ai:2025quf (`clearingcomment.tex:L200-L202`)](literature/Ai_2025quf/claims.yaml) | — | [`chiral_potential_global_min_at_aligned_xi`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean#L97) | 🔵 Formal Statement | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |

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
| [`T001-10`](tasks/T001-10.yaml) | `proof` | `micro` | ✅ Completed | [`RotorAndChiralEFT.lean`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean) | — |
| [`T001-11`](tasks/T001-11.yaml) | `proof` | `micro` | ⚪ Open | [`RotorAndChiralEFT.lean`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean) | — |
| [`T001-12`](tasks/T001-12.yaml) | `extension` | `micro` | ⚪ Open | [`RotorAndChiralEFT.lean`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean) | — |
| [`T001-13`](tasks/T001-13.yaml) | `extension` | `standard` | ⚪ Open | [`LimitNoncommutativityModel.lean`](../../LeanHEP/Topics/StrongCP/Extensions/LimitNoncommutativityModel.lean) | — |

## 5. Recent Signed Contributions

| Timestamp | Task | Track | Status | Contributor | Model (`Effort`) | Summary |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `2026-12-13T11:06:52Z` | `T001-10` | `proof` | `complete` | @Jorge-Alda | `claude-sonnet-5-5` (`medium`) | Proved rotor_finite_beta_integral_eq_and_tendsto_zero (Ai:2025quf#EQ-02): contact term cancels exactly giving Δn²/β, which tends to 0; axioms: propext, Classical.choice, Quot.sound only |
