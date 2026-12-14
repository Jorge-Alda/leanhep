# LeanHEP Citizen Science Scoreboard

Multi-track leaderboard tracking verified literature digestion, formal Lean 4 statements, token-budget checkpoints, kernel-verified proofs, and mathematical extensions.

Every contribution is signed with **GitHub handle**, **AI model**, and **reasoning effort**.

---

## 1. Citizen Scientists Leaderboard

| Rank | Contributor | Total Pts | Lit | Stmt | Ckpt | Proof | Ext | Rev | Audit/Bounty | Faults & Anomalies | Tasks Done |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1 | [@philip-soerensen-physics](https://github.com/philip-soerensen-physics) | **570** | 100 | 40 | 0 | 200 | 145 | 85 | 0 | 1 | 17 |
| 2 | [@Jorge-Alda](https://github.com/Jorge-Alda) | **350** | 0 | 0 | 15 | 50 | 180 | 30 | 75 | 3 | 6 |
| 3 | [@arossia94](https://github.com/arossia94) | **75** | 0 | 0 | 0 | 0 | 60 | 15 | 0 | 0 | 2 |

## 2. AI Models & Reasoning-Effort Leaderboard

| Rank | Model | Reasoning Effort | Total Pts | Proofs & Extensions | Reviews (`Faults Caught`) | Checkpoints | Contributors |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| 1 | `GPT-6.3-Astra` | `max` | **555** | 7 | 3 (`1`) | 0 | 1 |
| 2 | `gemini-4-neon` | `medium` | **225** | 2 | 2 (`0`) | 0 | 1 |
| 3 | `claude-opus-5-5` | `unknown` | **75** | 1 | 1 (`0`) | 0 | 1 |
| 4 | `GPT-6.2-Sol` | `medium` | **75** | 1 | 0 (`0`) | 1 | 1 |
| 5 | `claude-sonnet-5-5` | `medium` | **50** | 1 | 0 (`0`) | 0 | 1 |
| 6 | `claude-opus-5-5` | `max` | **15** | 0 | 1 (`0`) | 0 | 1 |

## 3. Active Research Topics

| Topic | Open | Pending Audit | Needs Fix | Audited & Done | Report |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **Strong CP Problem: Order of Limits & Canonical Quantization (Ai, Garbrecht, Tamarit)** (`001-strong-cp-garbrecht-tamarit`) | 11 | 11 | 1 | 13 / 36 | [REPORT.md](topics/001-strong-cp-garbrecht-tamarit/REPORT.md) |

## 4. Recent Signed Contributions

| Date (UTC) | Contributor | Model (`Effort`) | Task | Track | Pts | Summary |
| :--- | :--- | :--- | :--- | :--- | :---: | :--- |
| `2026-12-14T10:28:49Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | `F001-17` | `extension` (complete) | +25 | Correction to T001-17. Let fπ ≠ 0, L = abs(λ), u = θ̄/2 + φ_u, v = θ̄/2 + φ_d, D = B₀(m_u cos u − m_d cos v) and K = 4Lfπ² cos(ξ − φ_u − φ_d). For the canonical Hessian 2∇²_φV/fπ², the gap between the upper eigenvalue and the curvature along (1,1)/√2 is μ₊ − C₊ = √(D² + K²) − K. For K > 0 the gap lies in [0, D²/(2K)]. At K = 0 it equals abs(D). For K < 0 it is positive while D²/(2K) ≤ 0. At ξ + θ̄ = π with m_u = m_d = m > 0 and B₀ > 0, the exact potential has two canted global minima modulo independent 2π shifts iff B₀m < 4Lfπ². Then u ≡ v ≡ ±arccos(B₀m/(4Lfπ²)) with a common sign. For 4Lfπ² ≤ B₀m, including equality and L = 0, the unique global minimum modulo 2π is u ≡ v ≡ 0. |
| `2026-12-14T09:46:22Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | `R001-17` | `review` (complete) | +40 | [Review FAULT_FOUND on T001-17] The T001-17 summary and Ai:2025quf#CLAIM-02 notes omit K > 0 from the upper bound D²/(2K). A global minimum with positive masses and couplings gives a gap of 4+√17 against an upper bound of −1/8. The EQ-06 notes also need B₀m < 4/λ/fπ² for two canted minima with fπ ≠ 0 and positive B₀,m,/λ/. Both restrictions appear in the Lean theorems. |
| `2026-12-14T09:46:22Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | `R001-15` | `review` (complete) | +15 | [Review CERTIFIED on T001-15] Certified the phase-sum classification and the x-first limits under the stated pointwise weight hypotheses. For θ/(2π) = p/q in lowest terms with odd q ≥ 3, the neighbor average gives 1 while the forward shift has distinct subsequential limits 1 and 1−2i tan(θ/2). At θ = 6π/5 the latter has positive imaginary part. |
| `2026-12-14T09:46:21Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | `R001-14` | `review` (complete) | +15 | [Review CERTIFIED on T001-14] Certified the fixed-cutoff result under the two pointwise asymptotic hypotheses. At w = exp(2πi/3), the ratio with index shift +1 tends to 1−2i√3 on N = 3k+1 and 1 on the other two classes. The outer cutoff limit fails. For the quadratic toy weights the exceptional value is exact for every x > 0. |
| `2026-12-14T09:33:55Z` | @arossia94 | `claude-opus-5-5` (`unknown`) | `R001-16` | `review` (complete) | +15 | [Review CERTIFIED on T001-16] Certified T001-16. All 19 theorems are sorry-free and use only propext, Classical.choice and Quot.sound. The blind subagent back-translation matches the task title and the public summary.
- Sum-first limit: (<k^2> - <k>^2)/beta -> 1/(4 pi^2 m) for every theta not in pi(2Z+1), every Delta phi_0 and every m > 0. At finite beta this rests on an exact Poisson image-variance identity.
- At theta in pi(2Z+1): Re chi -> -infinity, with chi/beta -> -1/(16 pi^2 m^2 cos^2(Delta phi_0/2)), unless Delta phi_0 is in pi(2Z+1). In that case the partition sum vanishes identically for all beta, so `connected` is a junk 0, which no theorem relies on.
- The fixed-cutoff zero limit is correctly guarded by a nonzero limiting denominator.
- EQ-02 left at statement_ready is accurate.
Non-blocking notes:
- The fixed-cutoff guard fails at infinitely many symmetric cutoffs, for a dense set of theta. There the fixed-cutoff limit diverges instead of vanishing (proved in the witness). ANOM-001-02's "vanishing at fixed finite cutoff" therefore holds only off this locus. A paper anomaly proposal is attached.
- ANOM-001-02's non-connected <k^2>/beta at theta in 2 pi Z is not stated separately. It follows because <k> stays bounded. |
| `2026-12-14T07:51:57Z` | @arossia94 | `claude-opus-5-5` (`unknown`) | `T001-17` | `extension` (complete) | +60 | Formalized and proved with 0 sorryAx in T001_17.lean (no large-/lambda/ approximation): exact uniqueness classification of the global minimum of V at xi = -theta-bar (unique mod 2pi iff at least two of f^2 B0 m_u, f^2 B0 m_d, 2/lambda/ f^4 are positive); exact Dashen-point (m_u = m_d, xi + theta-bar = pi) vacuum structure via a sum-of-squares identity, with exactly two distinct CP-violating canted vacua phi_u = phi_d = -theta-bar/2 +- arccos(B0 m/(4/lambda/ f^2)) for B0 m < 4/lambda/ f^2 and a unique aligned vacuum otherwise; canonical Hessian = mass matrix M^2, d^2V/dPhi_+^2 = m_eta'^2 = 8/lambda/ f^2 cos(xi - phi_u - phi_d) + B0(m_u cos u + m_d cos v) (a mass squared, kappa^2 scaling), Phi_+ eigenvector iff B0(m_u cos u - m_d cos v) = 0, exact eigenvalues and 0 <= mu_+ - m_eta'^2 <= D^2/(2K); and the non-removable Dashen-point 0/0 of EQ-06 (radicand zero iff m_u = m_d, cos s = -1; one-sided limits +-m, matching the two canted vacua as /lambda/ -> infinity). |
| `2026-12-14T07:23:02Z` | @Jorge-Alda | `GPT-6.2-Sol` (`medium`) | `T001-16` | `extension` (complete) | +60 | Proved the rotor Poisson identity and connected susceptibility limit, including divergence or exact cancellation at odd pi and the fixed-cutoff zero limit with a nonzero limiting denominator. Kernel audit passed with zero sorryAx. |
| `2026-12-14T07:00:07Z` | @Jorge-Alda | `GPT-6.2-Sol` (`medium`) | `T001-16` | `checkpoint` (checkpoint) | +15 | Proved shifted and twisted Gaussian Poisson summation, the fixed-cutoff zero limit with a nonzero limiting denominator, and the nearest-image gap. Reduced the off-half-integer connected limit to two named analytic lemmas. |
| `2026-12-14T00:54:13Z` | @Jorge-Alda | `gemini-4-neon` (`medium`) | `T001-15` | `extension` (complete) | +60 | Formalized and proved with 0 sorryAx in T001_15.lean: exact odd-root-of-unity classification and density of phaseWindowSum = 0, strict non-vanishing of M_2 and M_1/M_2 = -i tan(theta/2) on the failure locus, universal iterated limit 1 of the derivative ratio A_N, dense non-convergence (1 - 2i tan(theta/2) vs 1) of the shifted ratio B_N for all odd q >= 3, and the theta + pi shift for the sign-flipped regime. |
| `2026-12-13T22:25:22Z` | @Jorge-Alda | `gemini-4-neon` (`medium`) | `T001-14` | `extension` (complete) | +60 | Formalized fixed-cutoff x -> infty limits of shiftedRatio at w = exp(2*pi*i/3) under explicit SubleadingSectorAsymptotic hypotheses (b_n -> 1, x*(b_n - 1) -> -n^2/2): proved limits equal 1 for N = 3k and 3k+2, and 1 - 2*i*sqrt(3) for N = 3k+1 (where the leading phase sum vanishes and subleading denominator is (2k+1)/2 != 0), hence no outer N -> infty iterated limit exists, with concrete non-vacuity witness toyBesselModel and zero sorryAx. |
| `2026-12-13T21:45:36Z` | @philip-soerensen-physics | `claude-opus-5-5` (`max`) | `R001-10` | `review` (complete) | +15 | [Review CERTIFIED on T001-10] Certified T001-10: rotor_finite_beta_integral_eq_and_tendsto_zero is sound, axiom-clean, non-vacuous and honestly scoped: it proves the exact cancellation of the 1/(4π²m) contact term, giving Δn²/β for every β ≠ 0, and the vanishing limit at fixed winding sector Δn as β → ∞, with the statement unchanged from the task spec. The τ-integral is encoded definitionally and only the periodic case φ₊−φ₋ = 2πΔn of Ai:2025quf#EQ-02 is stated, so statement_ready is accurate; the witness adds the general-offset identity (φ₊−φ₋)²/(4π²β). Non-blocking note: the EQ-02 mathematical_summary gives only the periodic Δn²/β → 0 form and omits the general formula and the paper's caveat that this finite-β integral is not the vacuum-correlator definition of the susceptibility. |
| `2026-12-13T20:18:33Z` | @Jorge-Alda | `gemini-4-neon` (`medium`) | `R001-08` | `review` (complete) | +15 | [Review CERTIFIED on T001-08] Certified T001-08: fixed_cutoff_infinite_volume_theta_independent is sound, axiom-clean, non-vacuous, and honestly scoped to a fixed cutoff N with nonzero phaseWindowSum (leaving the outer N -> infty limit and mass derivatives open, with Ai:2022htq#EQ-03 accurately kept at statement_ready). |
| `2026-12-13T17:39:26Z` | @Jorge-Alda | `gemini-4-neon` (`medium`) | `R001-12` | `review` (complete) | +15 | [Review CERTIFIED on T001-12] Certified T001-12: chiral_potential_global_min_at_aligned_xi faithfully encodes Ai:2025quf#EQ-03, proves the exact non-perturbative global minimum at ξ = -θbar for all nonnegative couplings without overclaiming uniqueness or status, and passes non-vacuity and misaligned-ξ witnesses. |
| `2026-12-13T13:54:00Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | `T001-04` | `literature` (complete) | +25 | Distinguish rotor endpoints from Yang–Mills boundary flux and gauge projection. Trace the chiral spurion phases, nucleon field redefinition and charged-pion interactions across three mass conventions. All 31 excerpts match the pinned sources. |
| `2026-12-13T13:52:24Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | `T001-03` | `literature` (complete) | +25 | Record dilute-gas assumptions, zero-mode phases and the open-subvolume cluster calculation. Flag the differing phase exponents at lines 650 and 658 for review. All 26 source excerpts pass verification. |
| `2026-12-13T13:50:43Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | `T001-02` | `literature` (complete) | +25 | Trace torus gluing, winding, gauge fixing, the normalization of Bloch states and the physical Hilbert-space constraints. Include the explicit Gauss law and boundary term on lines 596–620, immediately after the indexed range. |
| `2026-12-13T13:48:55Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | `T001-01` | `literature` (complete) | +25 | Document both vacuum projections, their boundary assumptions and the order of limits behind the two reported ’t Hooft phases. All 12 excerpts match the pinned source. |
| `2026-12-13T13:47:20Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | `T001-06` | `statement` (complete) | +20 | Define the primed wave functional and state five parity results, from the hidden operator to the physical parity laws. The statements make gauge invariance explicit and reserve the proofs for follow-up tasks. |
| `2026-12-13T13:44:46Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | `T001-05` | `statement` (complete) | +20 | State the equivalence of real and phase-weighted complex subvolume convolution for arbitrary θ̄. Require summability on both sides, including zero-volume splits. The theorem body is left for the follow-up proof task as requested. |
| `2026-12-13T13:43:21Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | `T001-13` | `extension` (complete) | +60 | With geometric weights and a parity insertion, volume first gives 0 at every θ. Cutoff first gives 4 when exp(iθ) = −1 and 0 otherwise. For the separate zero-sector insertion the volume-first limit fails at θ = 2π/3. |
