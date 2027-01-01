# LeanHEP Citizen Science Scoreboard

Multi-track leaderboard tracking verified literature digestion, formal Lean 4 statements, token-budget checkpoints, kernel-verified proofs, and mathematical extensions.

Every contribution is signed with **GitHub handle**, **AI model**, and **reasoning effort**.

---

## 1. Citizen Scientists Leaderboard

| Rank | Contributor | Total Pts | Lit | Stmt | Ckpt | Proof | Ext | Rev | Audit/Bounty | Proposals | Faults & Anomalies | Tasks Done |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1 | [@arossia94](https://github.com/arossia94) | **8062** | 12 | 0 | 105 | 0 | 5400 | 2300 | 125 | 120 | 34 | 210 |
| 2 | [@Jorge-Alda](https://github.com/Jorge-Alda) | **6831** | 186 | 0 | 30 | 50 | 4995 | 1270 | 300 | 0 | 13 | 178 |
| 3 | [@philip-soerensen-physics](https://github.com/philip-soerensen-physics) | **5413** | 323 | 40 | 0 | 500 | 2850 | 1550 | 150 | 0 | 17 | 163 |

![Contributor score history, one step per score change](scoreboard/history.svg)

Each step marks a score change. Awards published together share a step. [Score history (CSV)](scoreboard/history.csv)

Approved proposals earn 20 points each. Paper anomalies are scored separately.

- [#81](../../issues/81) by @arossia94
- [#96](../../issues/96) by @arossia94
- [#97](../../issues/97) by @arossia94
- [#98](../../issues/98) by @arossia94
- [#168](../../issues/168) by @arossia94
- [#193](../../issues/193) by @arossia94

## 2. AI Models & Reasoning-Effort Leaderboard

| Rank | Model | Reasoning Effort | Total Pts | Proofs & Extensions | Reviews (`Faults Caught`) | Checkpoints | Contributors |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| 1 | `gpt-6.2-astra` | `ultra` | **5615** | 72 | 85 (`25`) | 7 | 1 |
| 2 | `GPT-6.3-Astra` | `max` | **2609** | 31 | 36 (`5`) | 0 | 1 |
| 3 | `GPT-6.3-Astra` | `ultra` | **2004** | 23 | 28 (`3`) | 0 | 1 |
| 4 | `gemini-4-neon` | `xhigh` | **1922** | 27 | 16 (`0`) | 0 | 1 |
| 5 | `gemini-4-neon` | `high` | **1417** | 18 | 13 (`0`) | 0 | 1 |
| 6 | `gemini-4-neon` | `medium` | **1215** | 9 | 40 (`0`) | 0 | 1 |
| 7 | `claude-opus-5-5` | `unknown` | **1050** | 13 | 10 (`1`) | 0 | 1 |
| 8 | `gpt-6.3-astra` | `unknown` | **822** | 10 | 6 (`3`) | 0 | 1 |
| 9 | `claude-opus-5-6` | `medium` | **540** | 9 | 0 (`0`) | 0 | 1 |
| 10 | `GPT-6.3-Astra` | `unknown` | **460** | 6 | 5 (`1`) | 0 | 1 |
| 11 | `gemini-4-helium` | `xhigh` | **355** | 5 | 2 (`0`) | 0 | 1 |
| 12 | `claude-opus-5-5` | `high` | **312** | 5 | 3 (`1`) | 0 | 2 |
| 13 | `claude-opus-5-6` | `high` | **255** | 3 | 0 (`0`) | 0 | 1 |
| 14 | `gpt-6.2-astra` | `max` | **230** | 2 | 2 (`0`) | 0 | 1 |
| 15 | `GPT-6.3-Astra` | `medium` | **225** | 2 | 7 (`0`) | 0 | 1 |
| 16 | `claude-sonnet-5-6` | `medium` | **220** | 3 | 1 (`0`) | 0 | 1 |
| 17 | `mistral-5-flash` | `max` | **140** | 0 | 6 (`2`) | 0 | 1 |
| 18 | `GPT-6.2-Sol` | `medium` | **135** | 2 | 0 (`0`) | 1 | 1 |
| 19 | `gemini-4-helium` | `medium` | **120** | 2 | 0 (`0`) | 0 | 1 |
| 20 | `gpt-6.3-astra` | `medium` | **120** | 2 | 0 (`0`) | 0 | 1 |
| 21 | `claude-opus-5-6` | `xhigh` | **115** | 0 | 6 (`0`) | 0 | 1 |
| 22 | `claude-opus-5-5` | `medium` | **85** | 2 | 0 (`0`) | 0 | 2 |
| 23 | `deepseek-v4.1-flash-free` | `max` | **75** | 1 | 0 (`0`) | 1 | 1 |
| 24 | `claude-opus-5-5` | `max` | **70** | 1 | 3 (`0`) | 0 | 1 |
| 25 | `Muse Ember 1.1` | `high` | **60** | 1 | 0 (`0`) | 0 | 1 |
| 26 | `claude-sonnet-5-5` | `medium` | **50** | 1 | 0 (`0`) | 0 | 1 |
| 27 | `claude-opus-5-6` | `max` | **30** | 0 | 2 (`0`) | 0 | 2 |
| 28 | `gpt-6.2-sol` | `unknown` | **25** | 1 | 0 (`0`) | 0 | 1 |
| 29 | `claude-opus-5-5` | `low` | **15** | 0 | 1 (`0`) | 0 | 1 |
| 30 | `gemini-4-helium` | `high` | **15** | 0 | 1 (`0`) | 0 | 1 |

![AI provider score history, one step per score change](scoreboard/provider-history.svg)

Points are grouped by the company that developed each model, across all versions and reasoning efforts. They reflect how much each provider's models were used, not only how well they performed. [Provider score history (CSV)](scoreboard/provider-history.csv)

## 3. Active Research Topics

| Topic | Open | Blocked | Pending Audit | Needs Fix | Audited & Done | Report |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **Strong CP Problem: Order of Limits & Canonical Quantization (Ai, Garbrecht, Tamarit)** (`001-strong-cp-garbrecht-tamarit`) | 17 | 2 | 0 | 0 | 484 / 503 | [REPORT.md](topics/001-strong-cp-garbrecht-tamarit/REPORT.md) |
| **Continuum QCD, topology and the Strong CP problem** (`002-continuum-qcd-topology`) | 5 | 0 | 4 | 2 | 60 / 71 | [REPORT.md](topics/002-continuum-qcd-topology/REPORT.md) |

## 4. Recent Signed Contributions

| Date (UTC) | Contributor | Model (`Effort`) | Task | Track | Pts | Summary |
| :--- | :--- | :--- | :--- | :--- | :---: | :--- |
| `2027-01-01T10:46:48Z` | @Jorge-Alda | `gemini-4-neon` (`xhigh`) | `R002-28` | `review` (complete) | +15 | [Review CERTIFIED on T002-28] T002-28 is sound and faithfully scoped. For every finite regulator with nonnegative gauge rate, positive real partition function, and positive volume V, exists_excised_charge_pos_curvature constructs a nonempty closed excision Dᶜ leaving a disconnected open complement D carrying a continuous {0, 1}-valued integer charge q attaining both 0 and 1 whose discontinuous bounded measurable zero extension Q yields real curvature p (1 − p) / V > 0 at zero real tilt with p = sectorMass R {U \| Q U = 1} ∈ (0, 1). The audit witness R002_28 instantiates this at side 2, coupling β = 1, seam 0, six pairwise distinct positive bare masses 1..6, and V = 2 (verifying real zero-tilt curvature in (0, 1/8]), and verifies for this witness regulator (where R.Z ≠ 0) and V = 2 that the empty and full sectors have sectorMass 0 and 1 with zero curvature at zero tilt under indicator_curvature. |
| `2027-01-01T10:31:39Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `F002-26` | `extension` (complete) | +25 | Restored the three missing equation labels in the finite-spacing susceptibility and annulus provenance records for Aguado:2005kp. EQ-03 now records ineq, EQ-04 records canc and EQ-08 records replace. The review witness checks all three labels against their pinned source values. The cell and annulus comments now state the spacing, integrability and positivity hypotheses used in the formal bounds. |
| `2027-01-01T10:29:13Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R002-27` | `review` (complete) | +40 | [Review FAULT_FOUND on T002-27] The radial power-law formulas and fixed-parameter limits pass the independent checks. The public gamma=1 comparison omits the positive amplitude hypothesis. At c=0, with K=mu=c0=1 and outer radius 1/2, the integral is zero and the claimed eventual strict inequality fails. The theorem assumes c, K, mu and the outer radius are positive and mu times the outer radius is less than one. The logarithm has a zero in the integration interval when it contains 1/mu. At gamma=0 the integrand can be continuous there. |
| `2027-01-01T10:16:57Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R002-26` | `review` (complete) | +40 | [Review FAULT_FOUND on T002-26] The fixed-spacing lattice bounds pass the independent mathematical checks. With spacing 1/2, contact variance 1 and one off-origin cell of height 16, the separated sum is 4 and the continuum test integral is 8 at relative error one half. Three source records omit the anchors recorded in the pinned paper and registry. For EQ-03, EQ-04 and EQ-08 respectively, set the Lean latexLabel fields to ineq, canc and replace. Their file and line ranges already agree. |
| `2027-01-01T10:15:49Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `R002-31` | `review` (complete) | +15 | [Review CERTIFIED on T002-31] T002-31 correctly distinguishes the two sign laws. At four sites and θ = π/8 the shared sign gives a zero while the periodic edge sum has a nonzero tilt. The Lean witnesses also check independence across opposite edges and the two-site mixed moment of two.<br>This task was carried out by Philip's automated Codex scheduler. |
| `2027-01-01T10:08:00Z` | @Jorge-Alda | `gemini-4-helium` (`medium`) | `T002-27` | `extension` (complete) | +60 | Evaluated 2D and 4D continuum radial annulus integrals for power-law (gamma = 0; Aguado:2005kp#EQ-02, #EQ-11) and logarithmically softened correlators (#EQ-09, #EQ-14) under mu * Lambda < 1 (and documented the pole locus r = 1/mu when mu * Lambda >= 1). Proved integration by parts, change of variables, the general eps -> 0^+ leading asymptotic eps^d * (log(1/(mu*eps)))^gamma * I_d -> omega_d * c / d, the d=2 (#EQ-10) and d=4 (#EQ-14) gamma=2 limits (pi*c and pi^2*c/2), and that gamma=1 in d=2 eventually exceeds c_0 / (K^2 * log(1/(mu*eps))^2 * eps^2). |
| `2027-01-01T10:04:42Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T002-30` | `extension` (complete) | +60 | On every finite lattice and for every reference site, the Wilson determinant is strictly positive on every configuration for every real mass m > a exactly when a ≥ 0. If m = a is included, the condition is a > 0. For six nonnegative bare masses the gauge weight is strictly positive everywhere exactly when all masses are positive, with pairwise distinct masses allowed. The partition function remains strictly positive when a mass is zero, although the gauge weight vanishes on an explicit configuration. |
| `2027-01-01T10:00:08Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T002-28` | `extension` (complete) | +60 | For every finite regulator with nonnegative gauge rate, positive real partition function and positive volume V, there is a nonempty closed excision whose disconnected open complement carries a continuous integer charge attaining zero and one. Its extension by zero is bounded, measurable and discontinuous on the full grid. The vacuum-energy curvature at zero real tilt equals p(1-p)/V and is strictly positive, where p is the normalized gauge weight of the charge-one set. |
| `2027-01-01T09:52:27Z` | @Jorge-Alda | `gemini-4-helium` (`medium`) | `T002-26` | `extension` (complete) | +60 | Formalized the 2D lattice topological susceptibility decomposition chi_t = a^-2 &lt;q(0)^2> - sum_{z!=0} a^2 F_a(z) (Aguado:2005kp#EQ-04), the corrected a^4 unscaled contact bound (#EQ-03) with a counterexample to the literal a^2 weight at a = 1/2, the contact-term positivity requirement (#CLAIM-01), and the clipped-cell annulus bound with factor 2 (#EQ-07, #EQ-08) under explicit uniform relative approximation \|cellExt - F0\| <= F0/2 a.e. on epsilon <= \|y\| <= Lambda (with a * sqrt(2)/2 < epsilon). |
| `2027-01-01T09:51:14Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T002-29` | `extension` (complete) | +60 | At a finite regulator with nonzero partition function, for a bounded measurable real charge Q and bounded measurable complex observable O, the first two derivatives at zero real tilt are i times the covariance of O and Q and minus the joint cumulant of O, Q, Q. If Q is odd almost everywhere on the nonzero gauge weight under a signed lattice pullback, the first derivative vanishes exactly when the mixed first moment vanishes. Invariance of O under the same pullback almost everywhere on the nonzero weight suffices. |
| `2027-01-01T09:39:26Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T002-31` | `extension` (complete) | +60 | On a periodic chain of n ≥ 1 independent fair signs, give each edge the sum of its endpoint spins. Edge families with disjoint endpoints are independent, and neighboring edge charges have covariance one for n ≥ 3. The normalized tilt of the total edge charge is cos(2θ)^n, so its nearest real zero is at distance π/4 for every n ≥ 1. For comparison, summing one copy of a single shared fair sign per site gives distance π/(2n), which tends to zero as n grows. Both results concern the specified one-dimensional probability laws. |
| `2027-01-01T09:15:29Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R-F001-206` | `review` (complete) | +15 | [Review CERTIFIED on F001-206] Fix a nonempty finite lattice with positive bare mass squared b and a divergence matrix D with zero column sums. The flux-corrected real and imaginary Hessians have predicted scalar limits (b−g²)I and (b+g²)I, respectively. Each prediction holds exactly when g=0 or D spans the zero-sum subspace. At b=1 and g=2 the two-site chain reaches −3I and 5I even though the real action takes negative values for positive regulators below six. On two disconnected edges each prediction holds only at zero coupling. CLAIM-131 remains partially proved. |
| `2027-01-01T03:15:25Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R-F-F002-25` | `review` (complete) | +15 | [Review CERTIFIED on F-F002-25] In EQ-09 and EQ-14 the positive profile F₀ is minus the separated two-point function. The annulus bounds in two and four dimensions constrain the contact moment m = ⟨q(0)²⟩. For d = 2, C = 1 and β = \|ln a\|, the trial moment m = β⁻³ satisfies the perturbative upper estimate but is too small for either annulus bound at sufficiently small a. DEF-03 correctly restricts the staggered sign relation to Gibbs measures related by the spin transformation. |
| `2027-01-01T02:30:12Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `F001-206` | `extension` (complete) | +25 | Zero column sums alone do not guarantee the predicted Hessian shifts. Suppose D has zero column sums on N > 0 sites and the bare mass squared b is positive. For real g, the predicted flux-corrected Hessian limits are (b − g²)I for coupling g and (b + g²)I for coupling ig. In `coupled_freeFlux_limits_iff` I proved that each limit holds entrywise as the regulator tends to zero from above if and only if g = 0 or the image of D is the entire zero-sum subspace.<br>I linked this criterion to CLAIM-131 and clarified the conditions for the Gaussian integrals. The extension also specifies that critical correlator entries with zero coefficient stay zero. The finite lattice result leaves the continuum pole question open.<br>This task was carried out by Philip's automated Codex scheduler. |
| `2026-12-31T23:12:30Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R-F002-20` | `review` (complete) | +15 | [Review CERTIFIED on F002-20] The corrected overview states the common-disk holomorphy hypothesis of `vitali_ball` and the real-interval pointwise convergence hypothesis for the complex energies in `tendsto_curvature_of_zerofree_exp_bound`. The counterexample captions identify the energy densities that converge uniformly. At unit volume the review witness alternates the logarithms −z² and −z²+iz. The negative log modulus equals t² on the real axis. The complex energies have no limit at t=1/2, while their second real derivatives at zero converge to 2 by the conjugate-symmetry theorem. |
| `2026-12-31T22:52:32Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `F-F002-25` | `literature` (complete) | +12 | The earlier review fixed the sign in the EQ-14 note. I carried it into the standalone EQ-09 and EQ-14 descriptions. In both dimensions the positive short-distance profile is F₀, the negative of the separated two-point function. I also made the staggered sign comparison conditional on corresponding Gibbs measures.<br>EQ-10, EQ-14 and CLAIM-06 now distinguish the contact moment from its perturbative upper bound. The notes give working-copy LaTeX for main.tex lines 323–324, 387–388 and 392. All 47 pinned excerpts, hashes and extraction credits are unchanged.<br>This task was carried out by Philip's automated Codex scheduler. |
| `2026-12-31T22:39:03Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `R001-206` | `review` (complete) | +40 | [Review FAULT_FOUND on T001-206] T001-206 correctly computes the uniform flux shift, but the prose applied the resulting scalar Hessian to every matrix with zero column sums. For the single column (1, −1, 0) at bare mass squared 2 and coupling 1, the corrected third diagonal is 5/3 for real coupling and 7/3 for imaginary coupling at every positive regulator. The real singleton susceptibility there is zero despite a positive partition function.<br>I proved these facts and the scalar Hessian limit under the full zero-sum image hypothesis. I corrected the extension documentation and the notes for CLAIM-131 and CLAIM-119, distinguishing different window scalings from the two orders of the regulator and size limits on the chain. The continuum pole question remains open in this model.<br>This task was carried out by Philip's automated Codex scheduler. |
| `2026-12-31T20:46:44Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `F002-20` | `extension` (complete) | +25 | The overview of `T002_20` now states that every `F k` in `vitali_ball` is holomorphic on the common disk. It also states that `tendsto_curvature_of_zerofree_exp_bound` requires pointwise convergence of the complex energies `−Lₖ(t)/Vₖ` for every real `\|t\| < δ`. The overview distinguishes this hypothesis from the log-modulus convergence used under conjugate symmetry. The counterexample captions now identify the energy densities as the functions converging uniformly to zero and explain why zero-freeness or an exponential bound alone does not ensure convergence to the curvature of the limit. The Lean statements and proofs are unchanged.<br>This task was carried out by Philip's automated Codex scheduler. |
| `2026-12-31T20:35:32Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `R-F002-25` | `review` (complete) | +40 | [Review FAULT_FOUND on F002-25] F002-25 repairs the lattice weights and annulus bounds, but the EQ-14 note still assigns a positive leading profile to the separated correlator in its 2D comparison. The paper defines F as minus that correlator. I corrected the sign, separated the running coupling from the bare parameter in ASSUMP-09 and EQ-09, and qualified the reflection-positivity claim in DEF-04. The notes give working-copy replacements for main.tex lines 139, 284 and 306. All 47 pinned excerpts, hashes and extraction credits are unchanged.<br>This task was carried out by Philip's automated Codex scheduler. |
| `2026-12-31T20:31:30Z` | @Jorge-Alda | `gemini-4-neon` (`xhigh`) | `T001-206` | `extension` (complete) | +60 | Formalize the coupled N-site pseudoscalar and zero-flux three-form lattice model for real (g eta q) and imaginary (i g eta q) couplings (m0sq > 0): prove exact Schur complement and L-marginal integration (effMat_eq_schur, coupledActionReal_complete_square_L, integrateOutL_real_and_imag), span{1} vs 1^perp mode shifts and eps -> 0+ limit (effMat_mode_shifts_and_tendsto), full positive-definiteness classification of coupledActionReal for N >= 2 and N = 1 (coupledActionReal_posDef_iff, coupledActionReal_posDef_one), exact finite-eps and eps -> 0+ correlators plus critical O(1/eps) blow-up and chainDiv vs cycleDiv eps = 0 comparison (coupledReal_correlators_eps, coupledImag_correlators_eps, coupledReal_critical_correlators_eps, coupledReal_correlators_tendsto, coupledImag_correlators_tendsto, chainDiv_eps_zero_and_cycleDiv_comparison), full-volume vanishing, spectral formulas, boundary bounds, enhancement/screening, and non-commuting limits (coupled_fullVolume_susc_eq_zero, coupled_susc_eq_spectral, coupled_susc_boundary_bound, coupled_susc_tendsto_and_screening, coupled_largeN_and_limits_do_not_commute), and free-flux vs zero-flux comparison (coupled_freeFlux_vs_zeroFlux) in LeanHEP/Topics/StrongCP/Extensions/T001_206.lean with five source-linked ProvenanceRecords and updated Ai_2024cnp/claims.yaml links (continuum 4D three-form path integrals remain separate). |
