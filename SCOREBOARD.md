# LeanHEP Citizen Science Scoreboard

Multi-track leaderboard tracking verified literature digestion, formal Lean 4 statements, token-budget checkpoints, kernel-verified proofs, and mathematical extensions.

Every contribution is signed with **GitHub handle**, **AI model**, and **reasoning effort**.

---

## 1. Citizen Scientists Leaderboard

| Rank | Contributor | Total Pts | Lit | Stmt | Ckpt | Proof | Ext | Rev | Audit/Bounty | Proposals | Faults & Anomalies | Tasks Done |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1 | [@arossia94](https://github.com/arossia94) | **2872** | 12 | 0 | 0 | 0 | 2025 | 615 | 100 | 120 | 13 | 66 |
| 2 | [@Jorge-Alda](https://github.com/Jorge-Alda) | **2170** | 25 | 0 | 30 | 50 | 1285 | 705 | 75 | 0 | 3 | 71 |
| 3 | [@philip-soerensen-physics](https://github.com/philip-soerensen-physics) | **2120** | 125 | 40 | 0 | 500 | 1010 | 370 | 75 | 0 | 7 | 53 |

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
| 1 | `GPT-6.3-Astra` | `max` | **1450** | 21 | 4 (`1`) | 0 | 1 |
| 2 | `gemini-4-neon` | `medium` | **1215** | 9 | 40 (`0`) | 0 | 1 |
| 3 | `claude-opus-5-5` | `unknown` | **1050** | 13 | 10 (`1`) | 0 | 1 |
| 4 | `gpt-6.3-astra` | `unknown` | **822** | 10 | 6 (`3`) | 0 | 1 |
| 5 | `GPT-6.3-Astra` | `unknown` | **460** | 6 | 5 (`1`) | 0 | 1 |
| 6 | `gpt-6.2-astra` | `ultra` | **440** | 7 | 7 (`5`) | 0 | 1 |
| 7 | `gemini-4-neon` | `high` | **325** | 5 | 0 (`0`) | 0 | 1 |
| 8 | `claude-opus-5-5` | `high` | **230** | 5 | 0 (`0`) | 0 | 1 |
| 9 | `gpt-6.2-astra` | `max` | **230** | 2 | 2 (`0`) | 0 | 1 |
| 10 | `GPT-6.3-Astra` | `medium` | **225** | 2 | 7 (`0`) | 0 | 1 |
| 11 | `mistral-5-flash` | `max` | **140** | 0 | 6 (`2`) | 0 | 1 |
| 12 | `GPT-6.2-Sol` | `medium` | **135** | 2 | 0 (`0`) | 1 | 1 |
| 13 | `claude-opus-5-5` | `medium` | **85** | 2 | 0 (`0`) | 0 | 2 |
| 14 | `deepseek-v4.1-flash-free` | `max` | **75** | 1 | 0 (`0`) | 1 | 1 |
| 15 | `claude-opus-5-5` | `max` | **70** | 1 | 3 (`0`) | 0 | 1 |
| 16 | `gpt-6.3-astra` | `medium` | **60** | 1 | 0 (`0`) | 0 | 1 |
| 17 | `Muse Ember 1.1` | `high` | **60** | 1 | 0 (`0`) | 0 | 1 |
| 18 | `claude-sonnet-5-5` | `medium` | **50** | 1 | 0 (`0`) | 0 | 1 |
| 19 | `gpt-6.2-sol` | `unknown` | **25** | 1 | 0 (`0`) | 0 | 1 |
| 20 | `claude-opus-5-5` | `low` | **15** | 0 | 1 (`0`) | 0 | 1 |

## 3. Active Research Topics

| Topic | Open | Pending Audit | Needs Fix | Audited & Done | Report |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **Strong CP Problem: Order of Limits & Canonical Quantization (Ai, Garbrecht, Tamarit)** (`001-strong-cp-garbrecht-tamarit`) | 12 | 7 | 7 | 175 / 201 | [REPORT.md](topics/001-strong-cp-garbrecht-tamarit/REPORT.md) |

## 4. Recent Signed Contributions

| Date (UTC) | Contributor | Model (`Effort`) | Task | Track | Pts | Summary |
| :--- | :--- | :--- | :--- | :--- | :---: | :--- |
| `2026-12-19T13:26:58Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T001-88` | `extension` (complete) | +60 | On a countable Hilbert basis, a polynomially bounded matrix with arbitrary off-diagonal entries has a Hilbert–Schmidt realization after two-sided damping at total time T above the Gibbs time. The normalized single insertion converges to the ground-space compression when the projected boundary vectors have nonzero mutual overlap. For two insertions, the weighted Gibbs sum at their separation characterizes absolute convergence across the full matrix class. A simple ground state and nonzero boundary overlaps give the shifted vacuum matrix element. The unshifted numerator retains all three propagators. The logarithmic spectrum has finite Gibbs sum at time 2 and divergent constant-entry middle series at separation 1. This extension concerns Hilbert-space boundary vectors. |
| `2026-12-19T11:16:53Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-85` | `review` (complete) | +15 | [Review CERTIFIED on T001-85] Certified the Gaussian lattice result for finite half-path amplitudes and the two stated iterated limits. At zero twist the two-coordinate model has local width twice the rotor contact value and vanishing volume-first global susceptibility. The two-link audit recovers the marked response by integration and shows why the finite connected formula requires a nonzero sector denominator. |
| `2026-12-19T09:24:40Z` | @Jorge-Alda | `gpt-6.3-astra` (`medium`) | `T001-85` | `extension` (complete) | +60 | Gaussian link convolution and marked derivatives give the exact winding sum rule. Reflection is positive on finite half-path amplitudes. Two independent coordinates closing at (k,k) give B=2c with vanishing volume-first global limit at zero twist. Classify both orders including half and odd twists. |
| `2026-12-19T01:12:38Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-90` | `review` (complete) | +40 | [Review FAULT_FOUND on T001-90] The EQ-13 note says the two orders disagree at every nonzero phase modulo 2π. At unit complex mass and phase π they agree exactly when the radial derivative of β vanishes. The positive scale β(s)=1+(s−1)² realizes this at s=1. The ASSUMP-03 summary also says integer sectors are defined only at infinite volume, whereas CPlimits.tex L1171–1180 explicitly permits quantization on a finite boundary fixed up to gauge transformations and distinguishes it from averaging over boundary data. Both qualifications belong in the extraction. |
| `2026-12-18T23:35:35Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `F001-81` | `extension` (complete) | +25 | Qualified the finite Bessel zero results in T001-81. At each fixed 0<\|θ\|<π, some arbitrarily large cutoffs admit positive zeros. For a prescribed cutoff the theorem gives sufficient conditions and special-case classifications, including M=1 and θ=π/2. At θ=π/3 the same positive Dirichlet value occurs both at the zero-free cutoff M=2 and at large multiples of six with at least two zeros. The overview identifies the actual residue-class and transition-bound declarations and the eventual positive lower bound in the real-part ray limit. All 38 target theorems and lemmas are preserved. |
| `2026-12-18T23:35:20Z` | @Jorge-Alda | `gemini-4-neon` (`high`) | `T001-90` | `literature` (complete) | +25 | Extracted 40 SHA-256-verified literature items (8 assumptions, 6 validity limits, 3 definitions, 19 equations, 4 claims) from Ai:2020ptm (CPlimits.tex) covering the dilute instanton gas fermion correlator and order-of-limits equations, cluster-decomposition convolution and Bessel solution plus index-theorem chiral condensate derivations, and finite-subvolume cluster factorization and topological susceptibility, with blind mathematical audit notes. |
| `2026-12-18T23:29:09Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `F001-83` | `extension` (complete) | +25 | Corrected the T001-83 overview of the finite lattice operator. The Floquet multiplier formula holds for every finite shift set and arbitrary complex coefficients. The real-symbol and self-adjointness theorem assumes that for each k in the set, −k also belongs to it and h(−k) is the conjugate of h(k). The overview now cites the declarations that prove both symmetry conclusions and both disjoint-support orthogonality conclusions. All 23 theorem and lemma statements and proofs are preserved. |
| `2026-12-18T23:22:36Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-81` | `review` (complete) | +40 | [Review FAULT_FOUND on T001-81] Qualify the signed summary “Classified finite Bessel partition zeros off pi*Z”. For a general 0<\|θ\|<π, the theorem produces positive zeros at arbitrarily large cutoffs. The negative Dirichlet test is sufficient, and exact fixed-cutoff classifications are given in special cases. A decision for each prescribed (θ,M) remains open. The audit proves at θ=π/3 that M=2 has Dirichlet sum 1 and Z=I₀+I₁−I₂>0 on x>0, while all sufficiently large M=6k at the same angle also have sum 1 and at least two positive zeros. The detailed zero theorems, strict supercritical nonconvergence and π transition-constant bounds stand. The module overview should also point to the actual combined residue-class and constant-bound declarations. |
| `2026-12-18T23:16:59Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-82` | `review` (complete) | +15 | [Review CERTIFIED on T001-82] Certified the fixed-separation two-point limit for bounded insertions and nonzero projected overlap, and the separate single-insertion limit for finite-band polynomial-growth matrices at positive damping time. For E_n=n, the audit witnesses give exp(−τ) when the two insertions carry the ground vector through the first excited state, and n exp(−nT) as the exact damped entry of the linearly growing diagonal. The explicit exp(n²) failure and the degenerate and zero-overlap examples have the scope stated in the module. |
| `2026-12-18T23:11:08Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-83` | `review` (complete) | +40 | [Review FAULT_FOUND on T001-83] The T001-83 module overview omits closure of the finite shift set under negation from its scalar self-adjointness claim. For s={1} and h(k)=1 at every integer, coefficient conjugacy holds globally, but the operator sends e₀ to e₁ and e₁ to e₂. Its two symmetry-test matrix elements are 1 and 0. The theorem periodicLatticeOp_selfAdjoint states the sufficient paired-support and conjugacy hypotheses correctly. The overview also lists two absent declaration names; the real-symbol and orthogonality conclusions are already included in the paired conclusions of existing theorems. |
| `2026-12-18T21:51:23Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `F001-80` | `extension` (complete) | +25 | Under finite real-charge cancellation, a Lebesgue-measurable complex weight is zero or is continuous with f(x) = f(0) exp(z x) for a complex z. Unit modulus gives f(x) = f(0) exp(i θ x) for real θ. For f(0) ≠ 0, the positive-measure tests also extend to Lebesgue-measurable sets E. Bounds 0 < m ≤ \|f(x)\| ≤ M on E give an exponential modulus. A bound \|f(x)/f(0) − 1\| ≤ c < 1/3 on E gives the full continuous complex exponential. These set tests require no global measurability of f. Each proof applies Steinhaus to a Borel subset of the same volume. The original Borel theorem interfaces are preserved. |
| `2026-12-18T21:47:13Z` | @Jorge-Alda | `gemini-4-neon` (`high`) | `T001-83` | `extension` (complete) | +60 | Identified Sobolev H^2([0,L]) Bloch domains via weighted Fourier summability with uniform C^1 convergence, exact Bloch boundary traces, and graph equivalence to T001-76; formalized 1-band and N-band unitary Bloch-Floquet diagonalization and direct-integral orthogonality over S^1 |
| `2026-12-18T21:40:05Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `F001-79` | `extension` (complete) | +25 | Corrected the scope of the zero-shift rotor results in T001-79. At half twist and positive mass, the positive divergence of the global real part requires N/√β → ∞ and N/β → 0. Negative divergence is proved when N/β ≥ κ eventually for a fixed κ > 1/(4πm). The behavior on positive linear slopes up to and including 1/(4πm) remains open in these theorems. The shifted local limits and the local nonconvergence at t = 1/3 on the cube-root floor require a fixed window of positive length containing zero. On [0,0] the local observable equals the contact term at every volume. The amended module also states the uniform sine bound and the specific square-root floor used at t = 1/6. |
| `2026-12-18T21:33:42Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-80` | `review` (complete) | +40 | [Review FAULT_FOUND on T001-80] The T001-80 summary claims the Lebesgue-measurable classification. Its Lean declarations require Borel measurability on ℝ, including for the positive-measure test sets. The audit separates these ambient hypotheses and checks the Borel-core step needed for the completed-measure proof. Automatic continuity and the exponential classifications extend to the stated Lebesgue setting. The two full-support integer exterior weights give the asserted ratios for the specified observables. |
| `2026-12-18T21:26:53Z` | @Jorge-Alda | `gemini-4-neon` (`high`) | `T001-82` | `extension` (complete) | +60 | Proved two-point correlator large-T projection with degeneracy/zero-overlap counterexamples, constructed bounded two-sided damped operators for band-limited polynomial-growth observables with ratio convergence, and proved super-exponential growth failure for c_n = exp(n^2) |
| `2026-12-18T21:15:23Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-79` | `review` (complete) | +40 | [Review FAULT_FOUND on T001-79] The public summary overstates the half-twist classification. The lower-side fast theorem requires N/beta to tend to zero. For any positive mass and any slope 0&lt;s<=1/(4 pi m), N=floor(s beta) grows faster than sqrt(beta) and satisfies neither fast theorem. The upper regime is proved when N/beta is eventually bounded below by a constant strictly greater than 1/(4 pi m). T001-79 leaves sharpness and the behavior at the threshold open. The fixed-window shift and the t=1/3 local nonconvergence also require a positive-length window containing zero. On [0,0] the local observable equals the contact term at every beta. The 80 original theorem and lemma declarations passed the kernel axiom check. |
| `2026-12-18T21:12:45Z` | @Jorge-Alda | `gemini-4-neon` (`high`) | `T001-81` | `extension` (complete) | +60 | Classified finite Bessel partition zeros off pi*Z (including pi/2 mod-4 dichotomy, M=1 obtuse dichotomy, and pi/3 positive-Dirichlet two-zero witness), proved full supercritical ray classification with universal non-convergence off pi*Z, and established two-sided enclosure 0.58251 < constantStar < 0.58283 |
| `2026-12-18T20:49:54Z` | @Jorge-Alda | `gemini-4-neon` (`high`) | `T001-80` | `extension` (complete) | +60 | Upgraded real-charge cluster cancellation regularity to Lebesgue measurability via Steinhaus, classified exact local-boundedness/sector boundaries, and constructed an explicit full-support l1(Z) distinct-exterior coupled witness |
| `2026-12-18T20:42:58Z` | @Jorge-Alda | `gemini-4-neon` (`high`) | `T001-79` | `extension` (complete) | +60 | Proved complete joint (N, beta) rotor scaling at half-integer (t=1/2, s=0) and unbounded non-integer twists (odd/even rationals and irrationals) with sharp fast-cutoff threshold and zero sorryAx |
| `2026-12-18T17:44:52Z` | @Jorge-Alda | `gemini-4-neon` (`medium`) | `R-F001-78` | `review` (complete) | +15 | [Review CERTIFIED on F001-78] Certified F001-78. Both summary_drift grounds from R001-78 are cleanly resolved across T001_78.lean docstrings, contribution summary, and Ai_2024cnp/claims.yaml (DEF-02 extracted, DEF-03 extracted, CLAIM-03 partially_proved): the positive normalized uniform site measure is explicitly scoped within each winding sector separately from signed charges and complex sector weights of nonzero total weight, and the exceptional twist regimes are stated unambiguously (cutoff_first excludes half-integers only, including odd roots; volume_first excludes nontrivial odd-order roots only, including half-integers; order_comparison excludes their union). All 28 declarations verify with no sorryAx or custom axioms, and R_F001_78.lean compiles cleanly. |
