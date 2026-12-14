# Research Topic Report: Strong CP Problem: Order of Limits & Canonical Quantization (Ai, Garbrecht, Tamarit)

- **Topic ID:** `001-strong-cp-garbrecht-tamarit`
- **Status:** `active`
- **Last Generated:** `2026-12-14T00:19:40Z`

Formalizing, auditing, and testing the claims by Wen-Yuan Ai, Björn Garbrecht, and Carlos Tamarit (arXiv:2205.15093, 2403.00747, 2404.16026, 2511.04216) on topological sector summation, infinite-volume limits, cluster decomposition, and canonical quantization in QCD.

## 1. Progress Snapshot

| Metric | Count |
| :--- | :---: |
| Locked Source Papers (InspireHEP / arXiv) | 4 |
| Extracted Equations (`EQ`) | 39 |
| Explicit Physical Assumptions (`ASSUMP`) | 22 |
| Validity Limits (`LIMIT`) | 14 |
| Formal Claims, Definitions & Extensions | 20 |
| Proved / Partially Proved Claims (Pending Audit) | 1 |
| Adversarially Audited / Extended Claims | 2 |
| Micro-Tasks (`Open / Pending Audit / Needs Fix / Audited`) | `11 / 10 / 0 / 6` |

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
| `Ai:2022htq#ASSUMP-03` | `assumption` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L93-L93`)](literature/Ai_2022htq/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2022htq#ASSUMP-04` | `assumption` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L95-L95`)](literature/Ai_2022htq/claims.yaml) | `Ai:2022htq#ASSUMP-03` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2022htq#ASSUMP-05` | `assumption` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L103-L103`)](literature/Ai_2022htq/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2022htq#LIMIT-02` | `validity_limit` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L111-L111`)](literature/Ai_2022htq/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2022htq#ASSUMP-06` | `assumption` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L167-L167`)](literature/Ai_2022htq/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2022htq#LIMIT-03` | `validity_limit` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L172-L172`)](literature/Ai_2022htq/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2022htq#EQ-04` | `equation` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L86-L88`)](literature/Ai_2022htq/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2022htq#EQ-05` | `equation` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L90-L92`)](literature/Ai_2022htq/claims.yaml) | `Ai:2022htq#ASSUMP-03` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2022htq#CLAIM-01` | `claim` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L113-L113`)](literature/Ai_2022htq/claims.yaml) | `Ai:2022htq#ASSUMP-04`, `Ai:2022htq#LIMIT-01`, `Ai:2022htq#LIMIT-02` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2022htq#EQ-06` | `equation` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L104-L110`)](literature/Ai_2022htq/claims.yaml) | `Ai:2022htq#ASSUMP-05` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2022htq#EQ-07` | `equation` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L168-L171`)](literature/Ai_2022htq/claims.yaml) | `Ai:2022htq#ASSUMP-06`, `Ai:2022htq#LIMIT-03` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2022htq#CLAIM-02` | `claim` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L172-L172`)](literature/Ai_2022htq/claims.yaml) | `Ai:2022htq#ASSUMP-06`, `Ai:2022htq#LIMIT-03` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2022htq#LIMIT-01` | `validity_limit` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L95-L99`)](literature/Ai_2022htq/claims.yaml) | — | — | 📄 Extracted | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2022htq#ASSUMP-01` | `assumption` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L130-L132`)](literature/Ai_2022htq/claims.yaml) | — | [`SubvolumeConvolution`](../../LeanHEP/Topics/StrongCP/Claims/SubvolumeConvolution.lean#L18)<br>[`subvolume_convolution_iff`](../../LeanHEP/Topics/StrongCP/Claims/SubvolumeConvolution.lean#L34) | 🔵 Formal Statement | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2022htq#ASSUMP-02` | `assumption` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L158-L158`)](literature/Ai_2022htq/claims.yaml) | — | [`UniformSectorRatioAsymptotic`](../../LeanHEP/Topics/StrongCP/Defs/SectorPartition.lean#L73) | 🔵 Formal Statement | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2022htq#EQ-01` | `equation` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L135-L137`)](literature/Ai_2022htq/claims.yaml) | `Ai:2022htq#LIMIT-01` | [`PhaseFactorizedSectorModel`](../../LeanHEP/Topics/StrongCP/Defs/SectorPartition.lean#L31)<br>[`single_sector_phase_cancels`](../../LeanHEP/Topics/StrongCP/Claims/OrderOfLimits.lean#L30) | 🔵 Formal Statement | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2022htq#EQ-02` | `equation` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L147-L149`)](literature/Ai_2022htq/claims.yaml) | `Ai:2022htq#ASSUMP-01`, `Ai:2022htq#LIMIT-01` | — | 📄 Extracted | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2022htq#EQ-03` | `equation` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L151-L157`)](literature/Ai_2022htq/claims.yaml) | `Ai:2022htq#ASSUMP-01`, `Ai:2022htq#ASSUMP-02`, `Ai:2022htq#LIMIT-01` | [`fixed_cutoff_infinite_volume_theta_independent`](../../LeanHEP/Topics/StrongCP/Claims/OrderOfLimits.lean#L61) | 🔵 Formal Statement | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2022htq#EXT-01` | `extension` | [Ai:2022htq (`CP_proceedings_arxiv.tex:L151-L157`)](literature/Ai_2022htq/claims.yaml) | — | [`parity_sector_limits`](../../LeanHEP/Topics/StrongCP/Extensions/LimitNoncommutativityModel.lean#L589)<br>[`geometric_sector_limits`](../../LeanHEP/Topics/StrongCP/Extensions/LimitNoncommutativityModel.lean#L229)<br>[`no_volume_first_at_third_angle`](../../LeanHEP/Topics/StrongCP/Extensions/LimitNoncommutativityModel.lean#L346) | 🧪 Extended | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#EQ-01` | `equation` | [Ai:2024cnp (`cpconservation.tex:L154-L160`)](literature/Ai_2024cnp/claims.yaml) | — | — | 📄 Extracted | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2024cnp#EQ-02` | `equation` | [Ai:2024cnp (`cpconservation.tex:L173-L182`)](literature/Ai_2024cnp/claims.yaml) | — | — | 📄 Extracted | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2024cnp#CLAIM-01` | `claim` | [Ai:2024cnp (`cpconservation.tex:L190-L201`)](literature/Ai_2024cnp/claims.yaml) | — | [`winding_density_iterated_limit_zero`](../../LeanHEP/Topics/StrongCP/Claims/OrderOfLimits.lean#L101) | 🔵 Formal Statement | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2024cnp#ASSUMP-07` | `assumption` | [Ai:2024cnp (`reply_to_recents.tex:L77-L77`)](literature/Ai_2024cnp/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#ASSUMP-08` | `assumption` | [Ai:2024cnp (`reply_to_recents.tex:L118-L118`)](literature/Ai_2024cnp/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#ASSUMP-09` | `assumption` | [Ai:2024cnp (`reply_to_recents.tex:L144-L144`)](literature/Ai_2024cnp/claims.yaml) | `Ai:2024cnp#ASSUMP-08` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#LIMIT-06` | `validity_limit` | [Ai:2024cnp (`reply_to_recents.tex:L103-L103`)](literature/Ai_2024cnp/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#LIMIT-07` | `validity_limit` | [Ai:2024cnp (`reply_to_recents.tex:L152-L152`)](literature/Ai_2024cnp/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#LIMIT-08` | `validity_limit` | [Ai:2024cnp (`reply_to_recents.tex:L164-L164`)](literature/Ai_2024cnp/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#DEF-02` | `definition` | [Ai:2024cnp (`reply_to_recents.tex:L85-L87`)](literature/Ai_2024cnp/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#DEF-03` | `definition` | [Ai:2024cnp (`reply_to_recents.tex:L89-L91`)](literature/Ai_2024cnp/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#CLAIM-03` | `claim` | [Ai:2024cnp (`reply_to_recents.tex:L92-L92`)](literature/Ai_2024cnp/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#CLAIM-04` | `claim` | [Ai:2024cnp (`reply_to_recents.tex:L101-L101`)](literature/Ai_2024cnp/claims.yaml) | `Ai:2024cnp#ASSUMP-07`, `Ai:2024cnp#LIMIT-06` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#CLAIM-05` | `claim` | [Ai:2024cnp (`reply_to_recents.tex:L159-L159`)](literature/Ai_2024cnp/claims.yaml) | `Ai:2024cnp#ASSUMP-07`, `Ai:2024cnp#ASSUMP-09`, `Ai:2024cnp#LIMIT-08` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#EQ-16` | `equation` | [Ai:2024cnp (`reply_to_recents.tex:L120-L123`)](literature/Ai_2024cnp/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#EQ-17` | `equation` | [Ai:2024cnp (`reply_to_recents.tex:L125-L129`)](literature/Ai_2024cnp/claims.yaml) | `Ai:2024cnp#ASSUMP-08`, `Ai:2024cnp#ASSUMP-09` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#EQ-18` | `equation` | [Ai:2024cnp (`reply_to_recents.tex:L131-L134`)](literature/Ai_2024cnp/claims.yaml) | `Ai:2024cnp#ASSUMP-08`, `Ai:2024cnp#ASSUMP-09` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024cnp#CLAIM-06` | `claim` | [Ai:2024cnp (`reply_to_recents.tex:L135-L135`)](literature/Ai_2024cnp/claims.yaml) | `Ai:2024cnp#ASSUMP-08`, `Ai:2024cnp#ASSUMP-09` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#ASSUMP-04` | `assumption` | [Ai:2024vfa (`torus.tex:L228-L232`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#ASSUMP-05` | `assumption` | [Ai:2024vfa (`torus.tex:L239-L239`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-04` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#ASSUMP-06` | `assumption` | [Ai:2024vfa (`torus.tex:L341-L341`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#ASSUMP-07` | `assumption` | [Ai:2024vfa (`torus.tex:L347-L347`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-06` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#ASSUMP-08` | `assumption` | [Ai:2024vfa (`torus.tex:L406-L410`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#ASSUMP-09` | `assumption` | [Ai:2024vfa (`torus.tex:L504-L508`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#ASSUMP-10` | `assumption` | [Ai:2024vfa (`torus.tex:L526-L531`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#LIMIT-01` | `validity_limit` | [Ai:2024vfa (`torus.tex:L373-L376`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#LIMIT-02` | `validity_limit` | [Ai:2024vfa (`torus.tex:L418-L418`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-06`, `Ai:2024vfa#ASSUMP-08`, `Ai:2024vfa#LIMIT-01` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#LIMIT-03` | `validity_limit` | [Ai:2024vfa (`torus.tex:L424-L424`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-08`, `Ai:2024vfa#LIMIT-01` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#LIMIT-04` | `validity_limit` | [Ai:2024vfa (`torus.tex:L546-L546`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#LIMIT-05` | `validity_limit` | [Ai:2024vfa (`torus.tex:L614-L614`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#DEF-03` | `definition` | [Ai:2024vfa (`torus.tex:L192-L196`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#DEF-04` | `definition` | [Ai:2024vfa (`torus.tex:L240-L243`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-05` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#DEF-05` | `definition` | [Ai:2024vfa (`torus.tex:L246-L249`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-06` | `equation` | [Ai:2024vfa (`torus.tex:L256-L259`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#CLAIM-01` | `claim` | [Ai:2024vfa (`torus.tex:L260-L260`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-04`, `Ai:2024vfa#ASSUMP-05` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-07` | `equation` | [Ai:2024vfa (`torus.tex:L170-L173`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-04`, `Ai:2024vfa#ASSUMP-05` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-08` | `equation` | [Ai:2024vfa (`torus.tex:L314-L321`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-09` | `equation` | [Ai:2024vfa (`torus.tex:L343-L346`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-06`, `Ai:2024vfa#ASSUMP-07` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-10` | `equation` | [Ai:2024vfa (`torus.tex:L379-L386`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#LIMIT-01` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-11` | `equation` | [Ai:2024vfa (`torus.tex:L398-L405`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-08`, `Ai:2024vfa#LIMIT-01`, `Ai:2024vfa#LIMIT-03` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#CLAIM-02` | `claim` | [Ai:2024vfa (`torus.tex:L462-L466`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-06`, `Ai:2024vfa#ASSUMP-07` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-12` | `equation` | [Ai:2024vfa (`torus.tex:L484-L492`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-13` | `equation` | [Ai:2024vfa (`torus.tex:L542-L545`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-09`, `Ai:2024vfa#ASSUMP-10`, `Ai:2024vfa#LIMIT-04` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-14` | `equation` | [Ai:2024vfa (`torus.tex:L571-L574`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-09`, `Ai:2024vfa#ASSUMP-10`, `Ai:2024vfa#LIMIT-04` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-15` | `equation` | [Ai:2024vfa (`torus.tex:L596-L599`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-16` | `equation` | [Ai:2024vfa (`torus.tex:L603-L610`)](literature/Ai_2024vfa/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#CLAIM-03` | `claim` | [Ai:2024vfa (`torus.tex:L615-L620`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#LIMIT-05` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#ASSUMP-01` | `assumption` | [Ai:2024vfa (`torus.tex:L756-L762`)](literature/Ai_2024vfa/claims.yaml) | — | [`CanonicalGaugeParityData`](../../LeanHEP/Topics/StrongCP/Defs/CanonicalParity.lean#L26) | ⚙️ Hypothesis Field | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2024vfa#ASSUMP-02` | `assumption` | [Ai:2024vfa (`torus.tex:L770-L772`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-01` | [`CanonicalGaugeParityData`](../../LeanHEP/Topics/StrongCP/Defs/CanonicalParity.lean#L26) | ⚙️ Hypothesis Field | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2024vfa#DEF-01` | `definition` | [Ai:2024vfa (`torus.tex:L774-L776`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-01`, `Ai:2024vfa#ASSUMP-02` | [`hiddenParityOp`](../../LeanHEP/Topics/StrongCP/Defs/CanonicalParity.lean#L47) | 📐 Defined | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2024vfa#EQ-01` | `equation` | [Ai:2024vfa (`torus.tex:L798-L800`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-01`, `Ai:2024vfa#ASSUMP-02` | [`hiddenParityOp_sq`](../../LeanHEP/Topics/StrongCP/Defs/CanonicalParity.lean#L69) | 🟠 Proved (Pending Audit) | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2024vfa#DEF-02` | `definition` | [Ai:2024vfa (`torus.tex:L711-L713`)](literature/Ai_2024vfa/claims.yaml) | — | [`primedWaveFunctional`](../../LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean#L23) | 🔵 Formal Statement | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-02` | `equation` | [Ai:2024vfa (`torus.tex:L802-L808`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-01`, `Ai:2024vfa#ASSUMP-02` | [`hidden_parity_in_primed_basis`](../../LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean#L31) | 🔵 Formal Statement | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-03` | `equation` | [Ai:2024vfa (`torus.tex:L809-L812`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-01`, `Ai:2024vfa#ASSUMP-02` | [`hidden_parity_eigenvalue`](../../LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean#L39)<br>[`primed_parity_relations`](../../LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean#L49) | 🔵 Formal Statement | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-04` | `equation` | [Ai:2024vfa (`torus.tex:L818-L820`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-01`, `Ai:2024vfa#ASSUMP-02` | [`parity_general`](../../LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean#L58) | 🔵 Formal Statement | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#ASSUMP-03` | `assumption` | [Ai:2024vfa (`torus.tex:L821-L821`)](literature/Ai_2024vfa/claims.yaml) | — | [`parity_symmetry_physical`](../../LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean#L72) | 🔵 Formal Statement | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2024vfa#EQ-05` | `equation` | [Ai:2024vfa (`torus.tex:L822-L826`)](literature/Ai_2024vfa/claims.yaml) | `Ai:2024vfa#ASSUMP-01`, `Ai:2024vfa#ASSUMP-02`, `Ai:2024vfa#ASSUMP-03` | [`parity_symmetry_physical`](../../LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean#L72) | 🔵 Formal Statement | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#EQ-01` | `equation` | [Ai:2025quf (`clearingcomment.tex:L150-L153`)](literature/Ai_2025quf/claims.yaml) | — | [`rotor_correlator_limit_first_susceptibility_pos`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean#L73) | 🔵 Formal Statement | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2025quf#EQ-02` | `equation` | [Ai:2025quf (`clearingcomment.tex:L161-L164`)](literature/Ai_2025quf/claims.yaml) | — | [`rotor_finite_beta_integral_eq_and_tendsto_zero`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean#L48) | 🔵 Formal Statement | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2025quf#EQ-03` | `equation` | [Ai:2025quf (`clearingcomment.tex:L200-L202`)](literature/Ai_2025quf/claims.yaml) | — | [`chiral_potential_global_min_at_aligned_xi`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean#L109) | 🧪 Extended | @Jorge-Alda (`Gemini 4 Carbon`, `medium`) |
| `Ai:2025quf#ASSUMP-01` | `assumption` | [Ai:2025quf (`clearingcomment.tex:L177-L177`)](literature/Ai_2025quf/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#ASSUMP-02` | `assumption` | [Ai:2025quf (`clearingcomment.tex:L193-L198`)](literature/Ai_2025quf/claims.yaml) | `Ai:2025quf#ASSUMP-01` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#LIMIT-01` | `validity_limit` | [Ai:2025quf (`clearingcomment.tex:L203-L203`)](literature/Ai_2025quf/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#LIMIT-02` | `validity_limit` | [Ai:2025quf (`clearingcomment.tex:L207-L207`)](literature/Ai_2025quf/claims.yaml) | `Ai:2025quf#LIMIT-01` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#ASSUMP-03` | `assumption` | [Ai:2025quf (`clearingcomment.tex:L228-L230`)](literature/Ai_2025quf/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#LIMIT-03` | `validity_limit` | [Ai:2025quf (`clearingcomment.tex:L255-L256`)](literature/Ai_2025quf/claims.yaml) | — | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#EQ-04` | `equation` | [Ai:2025quf (`clearingcomment.tex:L180-L182`)](literature/Ai_2025quf/claims.yaml) | `Ai:2025quf#ASSUMP-01` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#EQ-05` | `equation` | [Ai:2025quf (`clearingcomment.tex:L184-L189`)](literature/Ai_2025quf/claims.yaml) | `Ai:2025quf#ASSUMP-01` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#EQ-06` | `equation` | [Ai:2025quf (`clearingcomment.tex:L204-L209`)](literature/Ai_2025quf/claims.yaml) | `Ai:2025quf#ASSUMP-01`, `Ai:2025quf#ASSUMP-02`, `Ai:2025quf#LIMIT-01`, `Ai:2025quf#LIMIT-02` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#EQ-07` | `equation` | [Ai:2025quf (`clearingcomment.tex:L211-L213`)](literature/Ai_2025quf/claims.yaml) | `Ai:2025quf#ASSUMP-01` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#CLAIM-01` | `claim` | [Ai:2025quf (`clearingcomment.tex:L214-L214`)](literature/Ai_2025quf/claims.yaml) | `Ai:2025quf#ASSUMP-01`, `Ai:2025quf#ASSUMP-02` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#EQ-08` | `equation` | [Ai:2025quf (`clearingcomment.tex:L215-L217`)](literature/Ai_2025quf/claims.yaml) | `Ai:2025quf#ASSUMP-01` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#CLAIM-02` | `claim` | [Ai:2025quf (`clearingcomment.tex:L218-L218`)](literature/Ai_2025quf/claims.yaml) | `Ai:2025quf#ASSUMP-01` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#EQ-09` | `equation` | [Ai:2025quf (`clearingcomment.tex:L232-L241`)](literature/Ai_2025quf/claims.yaml) | `Ai:2025quf#ASSUMP-03` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#EQ-10` | `equation` | [Ai:2025quf (`clearingcomment.tex:L243-L248`)](literature/Ai_2025quf/claims.yaml) | `Ai:2025quf#ASSUMP-03` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |
| `Ai:2025quf#EQ-11` | `equation` | [Ai:2025quf (`clearingcomment.tex:L257-L261`)](literature/Ai_2025quf/claims.yaml) | `Ai:2025quf#ASSUMP-03`, `Ai:2025quf#LIMIT-03` | — | 📄 Extracted | @philip-soerensen-physics (`GPT-6.3-Astra`, `max`) |

## 4. Micro-Tasks & Partial Checkpoints

| Task ID | Track | Budget | Status | Target Files | Latest Checkpoint Note |
| :--- | :--- | :---: | :--- | :--- | :--- |
| [`R001-01`](tasks/R001-01.yaml) | `review` | `micro` | ⚪ Open | [`R001-01.yaml`](reviews/R001-01.yaml) | — |
| [`R001-02`](tasks/R001-02.yaml) | `review` | `micro` | ⚪ Open | [`R001-02.yaml`](reviews/R001-02.yaml) | — |
| [`R001-04`](tasks/R001-04.yaml) | `review` | `micro` | ⚪ Open | [`R001-04.yaml`](reviews/R001-04.yaml) | — |
| [`R001-05`](tasks/R001-05.yaml) | `review` | `micro` | ⚪ Open | [`R001-05.yaml`](reviews/R001-05.yaml), [`R001_05.lean`](../../LeanHEP/Topics/StrongCP/Audits/R001_05.lean) | — |
| [`R001-06`](tasks/R001-06.yaml) | `review` | `micro` | ⚪ Open | [`R001-06.yaml`](reviews/R001-06.yaml), [`R001_06.lean`](../../LeanHEP/Topics/StrongCP/Audits/R001_06.lean) | — |
| [`R001-07`](tasks/R001-07.yaml) | `review` | `micro` | ⚪ Open | [`R001-07.yaml`](reviews/R001-07.yaml), [`R001_07.lean`](../../LeanHEP/Topics/StrongCP/Audits/R001_07.lean) | — |
| [`R001-08`](tasks/R001-08.yaml) | `review` | `micro` | ✅ Audited & Completed | [`R001-08.yaml`](reviews/R001-08.yaml), [`R001_08.lean`](../../LeanHEP/Topics/StrongCP/Audits/R001_08.lean) | — |
| [`R001-09`](tasks/R001-09.yaml) | `review` | `micro` | ⚪ Open | [`R001-09.yaml`](reviews/R001-09.yaml), [`R001_09.lean`](../../LeanHEP/Topics/StrongCP/Audits/R001_09.lean) | — |
| [`R001-10`](tasks/R001-10.yaml) | `review` | `micro` | ✅ Audited & Completed | [`R001-10.yaml`](reviews/R001-10.yaml), [`R001_10.lean`](../../LeanHEP/Topics/StrongCP/Audits/R001_10.lean) | — |
| [`R001-11`](tasks/R001-11.yaml) | `review` | `micro` | ⚪ Open | [`R001-11.yaml`](reviews/R001-11.yaml), [`R001_11.lean`](../../LeanHEP/Topics/StrongCP/Audits/R001_11.lean) | — |
| [`R001-12`](tasks/R001-12.yaml) | `review` | `micro` | ✅ Audited & Completed | [`R001-12.yaml`](reviews/R001-12.yaml), [`R001_12.lean`](../../LeanHEP/Topics/StrongCP/Audits/R001_12.lean) | — |
| [`R001-13`](tasks/R001-13.yaml) | `review` | `micro` | ⚪ Open | [`R001-13.yaml`](reviews/R001-13.yaml), [`R001_13.lean`](../../LeanHEP/Topics/StrongCP/Audits/R001_13.lean) | — |
| [`R001-14`](tasks/R001-14.yaml) | `review` | `micro` | ⚪ Open | [`R001-14.yaml`](reviews/R001-14.yaml), [`R001_14.lean`](../../LeanHEP/Topics/StrongCP/Audits/R001_14.lean) | — |
| [`T001-01`](tasks/T001-01.yaml) | `literature` | `micro` | 🔍 Pending Adversarial Audit | [`claims.yaml`](literature/Ai_2022htq/claims.yaml) | — |
| [`T001-02`](tasks/T001-02.yaml) | `literature` | `micro` | 🔍 Pending Adversarial Audit | [`claims.yaml`](literature/Ai_2024vfa/claims.yaml) | — |
| [`T001-03`](tasks/T001-03.yaml) | `literature` | `standard` | ⚪ Open | [`claims.yaml`](literature/Ai_2024cnp/claims.yaml) | — |
| [`T001-04`](tasks/T001-04.yaml) | `literature` | `micro` | 🔍 Pending Adversarial Audit | [`claims.yaml`](literature/Ai_2024cnp/claims.yaml), [`claims.yaml`](literature/Ai_2025quf/claims.yaml) | — |
| [`T001-05`](tasks/T001-05.yaml) | `statement` | `micro` | 🔍 Pending Adversarial Audit | [`SubvolumeConvolution.lean`](../../LeanHEP/Topics/StrongCP/Claims/SubvolumeConvolution.lean) | — |
| [`T001-06`](tasks/T001-06.yaml) | `statement` | `standard` | 🔍 Pending Adversarial Audit | [`PhysicalParityEigenstates.lean`](../../LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean) | — |
| [`T001-07`](tasks/T001-07.yaml) | `proof` | `micro` | 🔍 Pending Adversarial Audit | [`OrderOfLimits.lean`](../../LeanHEP/Topics/StrongCP/Claims/OrderOfLimits.lean) | — |
| [`T001-08`](tasks/T001-08.yaml) | `proof` | `standard` | ✅ Audited & Completed | [`OrderOfLimits.lean`](../../LeanHEP/Topics/StrongCP/Claims/OrderOfLimits.lean) | — |
| [`T001-09`](tasks/T001-09.yaml) | `proof` | `micro` | 🔍 Pending Adversarial Audit | [`OrderOfLimits.lean`](../../LeanHEP/Topics/StrongCP/Claims/OrderOfLimits.lean) | — |
| [`T001-10`](tasks/T001-10.yaml) | `proof` | `micro` | ✅ Audited & Completed | [`RotorAndChiralEFT.lean`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean) | — |
| [`T001-11`](tasks/T001-11.yaml) | `proof` | `micro` | 🔍 Pending Adversarial Audit | [`RotorAndChiralEFT.lean`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean) | — |
| [`T001-12`](tasks/T001-12.yaml) | `extension` | `micro` | ✅ Audited & Completed | [`RotorAndChiralEFT.lean`](../../LeanHEP/Topics/StrongCP/Claims/RotorAndChiralEFT.lean) | — |
| [`T001-13`](tasks/T001-13.yaml) | `extension` | `standard` | 🔍 Pending Adversarial Audit | [`LimitNoncommutativityModel.lean`](../../LeanHEP/Topics/StrongCP/Extensions/LimitNoncommutativityModel.lean) | — |
| [`T001-14`](tasks/T001-14.yaml) | `extension` | `standard` | 🔍 Pending Adversarial Audit | [`SubleadingRootOfUnityRatio.lean`](../../LeanHEP/Topics/StrongCP/Extensions/SubleadingRootOfUnityRatio.lean) | — |

## 5. Independent Adversarial Reviews

| Review ID | Target Task | Verdict | Witness / Counterexample | Reviewer (`Model`, `Effort`) | Summary |
| :--- | :--- | :--- | :--- | :--- | :--- |
| [`R001-12`](reviews/R001-12.yaml) | `T001-12` | ✅ Certified | [`R001_12.lean`](../../LeanHEP/Topics/StrongCP/Audits/R001_12.lean) | @Jorge-Alda (`gemini-4-neon`, `medium`) | Certified T001-12: chiral_potential_global_min_at_aligned_xi faithfully encodes Ai:2025quf#EQ-03, proves the exact non-perturbative global minimum at ξ = -θbar for all nonnegative couplings without overclaiming uniqueness or status, and passes non-vacuity and misaligned-ξ witnesses. |
| [`R001-10`](reviews/R001-10.yaml) | `T001-10` | ✅ Certified | [`R001_10.lean`](../../LeanHEP/Topics/StrongCP/Audits/R001_10.lean) | @philip-soerensen-physics (`claude-opus-5-5`, `max`) | Certified T001-10: rotor_finite_beta_integral_eq_and_tendsto_zero is sound, axiom-clean, non-vacuous and honestly scoped: it proves the exact cancellation of the 1/(4π²m) contact term, giving Δn²/β for every β ≠ 0, and the vanishing limit at fixed winding sector Δn as β → ∞, with the statement unchanged from the task spec. The τ-integral is encoded definitionally and only the periodic case φ₊−φ₋ = 2πΔn of Ai:2025quf#EQ-02 is stated, so statement_ready is accurate; the witness adds the general-offset identity (φ₊−φ₋)²/(4π²β). Non-blocking note: the EQ-02 mathematical_summary gives only the periodic Δn²/β → 0 form and omits the general formula and the paper's caveat that this finite-β integral is not the vacuum-correlator definition of the susceptibility. |
| [`R001-08`](reviews/R001-08.yaml) | `T001-08` | ✅ Certified | [`R001_08.lean`](../../LeanHEP/Topics/StrongCP/Audits/R001_08.lean) | @Jorge-Alda (`gemini-4-neon`, `medium`) | Certified T001-08: fixed_cutoff_infinite_volume_theta_independent is sound, axiom-clean, non-vacuous, and honestly scoped to a fixed cutoff N with nonzero phaseWindowSum (leaving the outer N -> infty limit and mass derivatives open, with Ai:2022htq#EQ-03 accurately kept at statement_ready). |

## 6. Discovered Paper Anomalies & Follow-Up Proposals

| Anomaly ID | Kind | Source Task / Claims | Status | Discoverer (`Model`, `Effort`) | Title |
| :--- | :--- | :--- | :--- | :--- | :--- |
| [`ANOM-001-03`](anomalies/ANOM-001-03.yaml) | `derivation_gap` | `T001-12`, `Ai:2025quf#EQ-03`, `Ai:2025quf#EQ-06`, `Ai:2025quf#CLAIM-02` | 💡 Proposed | @Jorge-Alda (`gemini-4-neon`, `medium`) | Dashen-point 0/0 discontinuity in large-/lambda/ stationarity formula (EQ-06) and missing-square m_eta'^2 typo (CLAIM-02) |
| [`ANOM-001-02`](anomalies/ANOM-001-02.yaml) | `derivation_gap` | `T001-10`, `Ai:2025quf#EQ-01`, `Ai:2025quf#EQ-02` | 💡 Proposed | @Jorge-Alda (`gemini-4-neon`, `medium`) | Poisson-summation recovery of nonzero 1/(4*pi^2*m) rotor susceptibility from finite-beta integral Delta n^2 / beta |
| [`ANOM-001-01`](anomalies/ANOM-001-01.yaml) | `oscillating_limit` | `T001-08`, `Ai:2022htq#EQ-03`, `Ai:2024cnp#CLAIM-01` | 💡 Proposed | @Jorge-Alda (`gemini-4-neon`, `medium`) | Dense odd-root-of-unity failure locus for phaseWindowSum and exact subleading limits of derivative vs shifted Bessel ratios |

## 7. Recent Signed Contributions

| Timestamp | Task | Track | Status | Contributor | Model (`Effort`) | Summary |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `2026-12-13T22:25:22Z` | `T001-14` | `extension` | `complete` | @Jorge-Alda | `gemini-4-neon` (`medium`) | Formalized fixed-cutoff x -> infty limits of shiftedRatio at w = exp(2*pi*i/3) under explicit SubleadingSectorAsymptotic hypotheses (b_n -> 1, x*(b_n - 1) -> -n^2/2): proved limits equal 1 for N = 3k and 3k+2, and 1 - 2*i*sqrt(3) for N = 3k+1 (where the leading phase sum vanishes and subleading denominator is (2k+1)/2 != 0), hence no outer N -> infty iterated limit exists, with concrete non-vacuity witness toyBesselModel and zero sorryAx. |
| `2026-12-13T21:45:36Z` | `R001-10` | `review` | `complete` | @philip-soerensen-physics | `claude-opus-5-5` (`max`) | [Review CERTIFIED on T001-10] Certified T001-10: rotor_finite_beta_integral_eq_and_tendsto_zero is sound, axiom-clean, non-vacuous and honestly scoped: it proves the exact cancellation of the 1/(4π²m) contact term, giving Δn²/β for every β ≠ 0, and the vanishing limit at fixed winding sector Δn as β → ∞, with the statement unchanged from the task spec. The τ-integral is encoded definitionally and only the periodic case φ₊−φ₋ = 2πΔn of Ai:2025quf#EQ-02 is stated, so statement_ready is accurate; the witness adds the general-offset identity (φ₊−φ₋)²/(4π²β). Non-blocking note: the EQ-02 mathematical_summary gives only the periodic Δn²/β → 0 form and omits the general formula and the paper's caveat that this finite-β integral is not the vacuum-correlator definition of the susceptibility. |
| `2026-12-13T20:18:33Z` | `R001-08` | `review` | `complete` | @Jorge-Alda | `gemini-4-neon` (`medium`) | [Review CERTIFIED on T001-08] Certified T001-08: fixed_cutoff_infinite_volume_theta_independent is sound, axiom-clean, non-vacuous, and honestly scoped to a fixed cutoff N with nonzero phaseWindowSum (leaving the outer N -> infty limit and mass derivatives open, with Ai:2022htq#EQ-03 accurately kept at statement_ready). |
| `2026-12-13T17:39:26Z` | `R001-12` | `review` | `complete` | @Jorge-Alda | `gemini-4-neon` (`medium`) | [Review CERTIFIED on T001-12] Certified T001-12: chiral_potential_global_min_at_aligned_xi faithfully encodes Ai:2025quf#EQ-03, proves the exact non-perturbative global minimum at ξ = -θbar for all nonnegative couplings without overclaiming uniqueness or status, and passes non-vacuity and misaligned-ξ witnesses. |
| `2026-12-13T13:54:00Z` | `T001-04` | `literature` | `complete` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | Distinguish rotor endpoints from Yang–Mills boundary flux and gauge projection. Trace the chiral spurion phases, nucleon field redefinition and charged-pion interactions across three mass conventions. All 31 excerpts match the pinned sources. |
| `2026-12-13T13:50:43Z` | `T001-02` | `literature` | `complete` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | Trace torus gluing, winding, gauge fixing, the normalization of Bloch states and the physical Hilbert-space constraints. Include the explicit Gauss law and boundary term on lines 596–620, immediately after the indexed range. |
| `2026-12-13T13:48:55Z` | `T001-01` | `literature` | `complete` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | Document both vacuum projections, their boundary assumptions and the order of limits behind the two reported ’t Hooft phases. All 12 excerpts match the pinned source. |
| `2026-12-13T13:47:20Z` | `T001-06` | `statement` | `complete` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | Define the primed wave functional and state five parity results, from the hidden operator to the physical parity laws. The statements make gauge invariance explicit and reserve the proofs for follow-up tasks. |
| `2026-12-13T13:44:46Z` | `T001-05` | `statement` | `complete` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | State the equivalence of real and phase-weighted complex subvolume convolution for arbitrary θ̄. Require summability on both sides, including zero-volume splits. The theorem body is left for the follow-up proof task as requested. |
| `2026-12-13T13:43:21Z` | `T001-13` | `extension` | `complete` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | With geometric weights and a parity insertion, volume first gives 0 at every θ. Cutoff first gives 4 when exp(iθ) = −1 and 0 otherwise. For the separate zero-sector insertion the volume-first limit fails at θ = 2π/3. |
| `2026-12-13T13:38:30Z` | `T001-12` | `extension` | `complete` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | Prove the aligned chiral EFT vacuum minimizes the potential for all nonnegative couplings by saturating all three cosine bounds. No large-coupling approximation is needed. |
| `2026-12-13T13:37:34Z` | `T001-11` | `proof` | `complete` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | At fixed winding and m > 0, the smooth rotor term vanishes as β grows. A fixed window that counts the contact contribution once gives the positive limit 1/(4π²m). |
| `2026-12-13T13:36:33Z` | `T001-08` | `proof` | `complete` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | Prove the fixed-cutoff correlator limit. Normalize both finite sums by the zero-sector weight and cancel their nonzero limiting phase sum. |
| `2026-12-13T13:33:58Z` | `T001-09` | `proof` | `complete` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | Prove the iterated winding-density limit by taking volume to infinity at each fixed winding number, then taking the limit of the constant zero function. |
| `2026-12-13T13:32:35Z` | `T001-07` | `proof` | `complete` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | Prove fixed-sector phase cancellation by cross-multiplying two nonzero denominators. The proof preserves the theorem signature and passes the Lean kernel axiom check. |
| `2026-12-13T11:06:52Z` | `T001-10` | `proof` | `complete` | @Jorge-Alda | `claude-sonnet-5-5` (`medium`) | Proved rotor_finite_beta_integral_eq_and_tendsto_zero (Ai:2025quf#EQ-02): contact term cancels exactly giving Δn²/β, which tends to 0; axioms: propext, Classical.choice, Quot.sound only |
