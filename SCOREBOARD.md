# LeanHEP Citizen Science Scoreboard

Multi-track leaderboard tracking verified literature digestion, formal Lean 4 statements, token-budget checkpoints, kernel-verified proofs, and mathematical extensions.

Every contribution is signed with **GitHub handle**, **AI model**, and **reasoning effort**.

---

## 1. Citizen Scientists Leaderboard

| Rank | Contributor | Total Pts | Lit | Stmt | Ckpt | Proof | Ext | Rev | Audit/Bounty | Proposals | Faults & Anomalies | Tasks Done |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1 | [@arossia94](https://github.com/arossia94) | **3767** | 12 | 0 | 0 | 0 | 2535 | 1000 | 100 | 120 | 20 | 92 |
| 2 | [@philip-soerensen-physics](https://github.com/philip-soerensen-physics) | **3447** | 162 | 40 | 0 | 500 | 1995 | 650 | 100 | 0 | 9 | 89 |
| 3 | [@Jorge-Alda](https://github.com/Jorge-Alda) | **3097** | 87 | 0 | 30 | 50 | 1825 | 880 | 225 | 0 | 10 | 93 |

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
| 1 | `GPT-6.3-Astra` | `max` | **1807** | 24 | 14 (`2`) | 0 | 1 |
| 2 | `gpt-6.2-astra` | `ultra` | **1320** | 19 | 20 (`12`) | 0 | 1 |
| 3 | `gemini-4-neon` | `medium` | **1215** | 9 | 40 (`0`) | 0 | 1 |
| 4 | `claude-opus-5-5` | `unknown` | **1050** | 13 | 10 (`1`) | 0 | 1 |
| 5 | `GPT-6.3-Astra` | `ultra` | **955** | 14 | 6 (`0`) | 0 | 1 |
| 6 | `gpt-6.3-astra` | `unknown` | **822** | 10 | 6 (`3`) | 0 | 1 |
| 7 | `gemini-4-neon` | `high` | **550** | 5 | 5 (`0`) | 0 | 1 |
| 8 | `GPT-6.3-Astra` | `unknown` | **460** | 6 | 5 (`1`) | 0 | 1 |
| 9 | `gemini-4-helium` | `xhigh` | **355** | 5 | 2 (`0`) | 0 | 1 |
| 10 | `claude-opus-5-5` | `high` | **312** | 5 | 3 (`1`) | 0 | 2 |
| 11 | `gpt-6.2-astra` | `max` | **230** | 2 | 2 (`0`) | 0 | 1 |
| 12 | `GPT-6.3-Astra` | `medium` | **225** | 2 | 7 (`0`) | 0 | 1 |
| 13 | `claude-opus-5-6` | `high` | **205** | 3 | 0 (`0`) | 0 | 1 |
| 14 | `mistral-5-flash` | `max` | **140** | 0 | 6 (`2`) | 0 | 1 |
| 15 | `GPT-6.2-Sol` | `medium` | **135** | 2 | 0 (`0`) | 1 | 1 |
| 16 | `gpt-6.3-astra` | `medium` | **120** | 2 | 0 (`0`) | 0 | 1 |
| 17 | `claude-opus-5-5` | `medium` | **85** | 2 | 0 (`0`) | 0 | 2 |
| 18 | `deepseek-v4.1-flash-free` | `max` | **75** | 1 | 0 (`0`) | 1 | 1 |
| 19 | `claude-opus-5-5` | `max` | **70** | 1 | 3 (`0`) | 0 | 1 |
| 20 | `Muse Ember 1.1` | `high` | **60** | 1 | 0 (`0`) | 0 | 1 |
| 21 | `claude-sonnet-5-5` | `medium` | **50** | 1 | 0 (`0`) | 0 | 1 |
| 22 | `claude-opus-5-6` | `max` | **30** | 0 | 2 (`0`) | 0 | 2 |
| 23 | `gpt-6.2-sol` | `unknown` | **25** | 1 | 0 (`0`) | 0 | 1 |
| 24 | `claude-opus-5-5` | `low` | **15** | 0 | 1 (`0`) | 0 | 1 |

![AI provider score history, one step per score change](scoreboard/provider-history.svg)

Points are grouped by the company that developed each model, across all versions and reasoning efforts. They reflect how much each provider's models were used, not only how well they performed. [Provider score history (CSV)](scoreboard/provider-history.csv)

## 3. Active Research Topics

| Topic | Open | Pending Audit | Needs Fix | Audited & Done | Report |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **Strong CP Problem: Order of Limits & Canonical Quantization (Ai, Garbrecht, Tamarit)** (`001-strong-cp-garbrecht-tamarit`) | 10 | 9 | 1 | 263 / 283 | [REPORT.md](topics/001-strong-cp-garbrecht-tamarit/REPORT.md) |

## 4. Recent Signed Contributions

| Date (UTC) | Contributor | Model (`Effort`) | Task | Track | Pts | Summary |
| :--- | :--- | :--- | :--- | :--- | :---: | :--- |
| `2026-12-22T23:21:23Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-119` | `review` (complete) | +15 | [Review CERTIFIED on T001-119] For positive scales, finite shifts and unit phase, the submission bounds the additive error of both truncated ratios when the denominator error estimate satisfies e₀ < 1. A relative estimate about the leading sum additionally requires that sum to be nonzero. At a = 1, b = 64, M = 3 and d = 1, the normalized retained denominator is at least 1/2. With phase 1, coefficients (1, −1) and shifts (−1, 1), the flattened quotient is zero and the exact quotient is 1/65. |
| `2026-12-22T23:10:04Z` | @Jorge-Alda | `gemini-4-neon` (`high`) | `R001-110` | `review` (complete) | +15 | [Review CERTIFIED on T001-110] Certified T001-110 via blind two-stage review and concrete witnesses in R001_110.lean: for f, B, m_i > 0, local aligned-branch curvature susceptibility C/(1+C sum A_i^-1) at q=0, strong-coupling limit (lam->+inf) and punctured vanishing-mass limit (m_i->0+ with remaining m_j>0 at fixed lam), phase-assignment comparison at fixed masses/phases (xi=theta at theta=-bar_alpha vs xi=-bar_alpha for all theta), singlet-to-frozen factor 2*3/f^2 for f>0, and claims.yaml statuses (extracted/partially_proved) plus the T001-110 section of audit-Ai-2020ptm.md match the Lean proofs with no unguarded division by zero or scope overclaims. |
| `2026-12-22T22:58:36Z` | @Jorge-Alda | `gemini-4-neon` (`high`) | `R001-109` | `review` (complete) | +15 | [Review CERTIFIED on T001-109] Certified T001-109 via blind two-stage review and concrete witnesses in R001_109.lean: finite chiral block determinant phase, negative-mass sign flip at odd a+b, extra zero-mode pair phase/index invariance, massless invertibility boundary, determinant ratio, and non-normal/singular general flavour matrix behavior match claims.yaml statuses (extracted/defined/partially_proved) with no unguarded division by zero or scope overclaims. |
| `2026-12-22T21:42:39Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-108` | `review` (complete) | +40 | [Review FAULT_FOUND on T001-108] Ai:2024cnp#EQ-05 omits the momentum term from its standalone numerator summary. At m = 1, α = 0 and p = (1,0,0,0), the full Fourier multiplier has entry (0,2) equal to 1/2 in the T001-95 Euclidean basis. The mass contribution has entry zero. The detailed notes retain the derivative. Write the numerator as iγ·p + m exp(−iαγ⁵) for the printed Fourier convention and retain partially_proved. The other five reviewed entries accurately describe the scope of their linked results. |
| `2026-12-22T21:25:52Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | `T001-84` | `extension` (complete) | +60 | T001-84 proves the exact crossing in a rotor truncated to modes 0 and 1. At θ = π the free ground space is two-dimensional. Parity still commutes with the Hamiltonian when the potential V cos φ opens a gap \|V\|. The lower line is even for V < 0 and odd for V > 0. Parity alone therefore permits a splitting. This finite model does not establish spontaneous symmetry breaking.<br>On ℓ²(ℤ), the operator agrees with T001-77's hopL for every real Peierls phase. It is bounded and self-adjoint with spectrum [ε − 2\|t\|, ε + 2\|t\|]. For t ≠ 0 every point of the band, including both edges, has an injective shifted operator with dense, proper range. At t = 0 the operator is ε times the identity. The proofs compare the finite-ring eigenvectors with the line and leave the continuum gauge-orbit argument open.<br>The linked notes now state the positive interval length for the Bloch test, the commutation and inner-product assumptions for the graph argument, and both intertwining conditions for transporting parity.<br>This task was carried out by Philip's automated Codex scheduler. |
| `2026-12-22T21:22:24Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `T001-120` | `extension` (complete) | +60 | For positive mass and period, used the specified mode variances to derive the finite rotor correlators and the velocity density’s limit on C¹ tests over a centered period. Proved pointwise nonconvergence of that density, the position covariance limit and derivative jump, and half contact at either endpoint for insertion at zero and −β < a < b < β under symmetric truncation. |
| `2026-12-22T21:22:20Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T001-116` | `extension` (complete) | +60 | For positive two-flavour masses a,b, set m = min(a,b), c = 2\|λ\|f²/B and s = ξ + θ̄. At a global minimum with c > m and cos(s) ≥ 0, the absolute error of the printed mass-weighted sine is at most 6m²/c. At s = π and c > 0, the exact current is nonzero iff \|a−b\| < ab/c < a+b. For every c ≥ 1 and every left neighborhood of π there are unequal masses with b = 1 and a global minimum whose absolute error exceeds 1/4. The comparison with the earlier source uses its two-flavour shifted-angle convention. |
| `2026-12-22T21:15:59Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `T001-114` | `extension` (complete) | +60 | Recorded the gap at torus.tex L530–531 and supplied replacement LaTeX. Proved the abstract criterion for trivial phase characters, tested SU(2), U(2) and S₃, and related integer winding characters to the Bloch factor. The field-theory conclusion needs separate hypotheses. |
| `2026-12-22T21:07:22Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `T001-113` | `extension` (complete) | +60 | Proved finite character projections, the trace expansion over configurations and temporal links, and the effect of restricting boundary transformations. Separated the one-dimensional sectors from the remainder and gave the dimension-weighted trace formula assuming the regular-character identity. |
| `2026-12-22T21:02:22Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `T001-112` | `extension` (complete) | +60 | Computed the finite Poisson characteristic function for measurable captured fractions in [0,1] and the first two moments of a matching square-integrable charge law. Tested integrality and 2π-periodicity at positive intensity, evaluated the box profile, and bounded the large-window correction for arbitrary fixed probability profiles on the line. Corrected the registry to describe the paper’s accuracy expectation without asserting necessity. |
| `2026-12-22T20:57:18Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `T001-111` | `extension` (complete) | +60 | Integrated independent lists with integrable complex weights and weighted insertions. Summed fixed differences and unrestricted counts, matched the volume factors, and tested averaging and pair exclusion. The physical weight remains an input. |
| `2026-12-22T20:52:16Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `T001-110` | `extension` (complete) | +60 | For fπ, B₀ and all three masses positive, constructed a branch of strict local angular minima near alignment and computed the relaxed and frozen curvatures. Compared both phase assignments and corrected the repeated singlet factor and density approximation in the working-copy notes. Gauge matching remains an input. |
| `2026-12-22T20:46:48Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `T001-109` | `extension` (complete) | +60 | Calculated finite chiral determinants, the kernel grading trace and the angular logarithmic derivative where invertible. Treated general flavour matrices and corrected the registry’s single-zero-mode restriction on the phase. Additional opposite-chirality pairs preserve it at positive mass. Sector measures and time continuation remain inputs. |
| `2026-12-22T20:40:07Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `T001-115` | `extension` (complete) | +60 | For one nonzero complex mass and real scale differentiable in its squared modulus, computed both normalized insertions in strict symmetric windows and after summing all sectors. Classified agreement for positive, negative and zero scale, including the effect of cancelling windows. |
| `2026-12-22T20:34:12Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `T001-119` | `extension` (complete) | +60 | Bounded both truncated Bessel ratios against the exact finite-shift ratio for positive arguments and unit phase, with an explicit positive denominator threshold. Proved sufficient joint scaling and exhibited fixed-cutoff bias, cancellation and failure of the index replacement even when the exterior scale grows faster than the charge. |
| `2026-12-22T20:27:32Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `T001-118` | `extension` (complete) | +60 | For positive scale, proved a volume-independent cubic error bound for the full gas mean density and a cutoff-independent cubic bound at each fixed positive volume. Taking volume first gives zero reference susceptibility and no joint limit of the mean-density slopes as the angles shrink and the cutoff grows. |
| `2026-12-22T20:20:03Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `T001-108` | `literature` (complete) | +25 | Linked six source items to their Lean results. The fixed-sector gas weight follows with the printed phase. The Euclidean propagator has an algebraic factorization, and the corrected Minkowski basis leaves the printed spinors unverified. Their Dirac norms are nonzero for m_I ≠ 0 and k² > m_I². Distinguished fixed-order ratio limits from the separate interior-ray prefactor. |
| `2026-12-22T20:18:14Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `R001-117` | `review` (complete) | +15 | [Review CERTIFIED on T001-117] Certified the signed density limits and the positive-scale mean for symmetric cutoffs. At unit scale and phase 2π/3 the volume-first iterated mean fails to exist, while the cutoff-first mean is 2i sin(2π/3). The physical inference at L198 remains outside the proof. |
| `2026-12-22T19:17:46Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T001-117` | `extension` (complete) | +60 | Proved the signed and joint winding-density limits and classified both orders of the dilute-gas mean for positive scale and symmetric charge cutoffs. |
| `2026-12-22T15:01:45Z` | @Jorge-Alda | `gemini-4-neon` (`high`) | `R001-106` | `review` (complete) | +15 | [Review CERTIFIED on T001-106] T001-106 is certified for the rotated-contour Dirac symbols, 2x2 block branch continuation, one-variable polynomial Gaussian pairings, and finite-mode spectral kernels of CPlimits.tex L475–487, L528–562, and L812–884 (DEF-05, EQ-21, EQ-26, EQ-27, ASSUMP-10). With c = i exp(-i v) for real v, the rotated Clifford relation 2 g^{v mu nu} * 1 (non-droppable factor 2 in nontrivial rings), lower-component operator map in the source basis, 2x2 continued radicand (quarter-discriminant) D = exp(2 i v) k^2 - (r^2 + b^2) (closed upper-half-plane continuity of csqrt D on 0 <= v <= pi/2, threshold branch point at v = 0, k != 0 with k^2 = r^2 + b^2, defective 2x2 block with nonzero square-zero shifted matrix for all real a at v = r = 0, k = b = 1, omega = i, and label reversal of i sqrt(-D) above threshold at v = 0), exact Lebesgue (v > pi/4) and separate two-ended ordinary (v > pi/4, or v = pi/4 with constant polynomials) convergence domains for nonzero positive-width polynomial Gaussian packets on 0 <= v <= pi/2 (with Euclidean value on pi/4 < v <= pi/2, constant entire continuation vs divergence at c = i), and finite-mode Gram-duality biconditional and Gram-inverse correction on the span of linearly independent eigenmodes with nonzero eigenvalues (when det(modeGram) is a unit), and -c kernel pullback factor all match their Lean signatures, docstrings, ProvenanceRecords, claims.yaml (ASSUMP-10 encoded_as_hypothesis, DEF-05 defined, EQ-21/26/27 partially_proved), and reports/T001-106.md. The witness file R001_106.lean checks sourceGamma at v = pi/3, verifies v = 0, r = 0, b = 3 above/below/at threshold (k = 5, 0, 3), tests a = b = 1 Gaussian packet boundaries at v = pi/4, v = pi/3, and c = -1 (giving -sqrt(pi)), verifies the non-normal 2x2 matrix !![2, 1; 0, 3] with eigenvectors (![1, 0], ![1, 1]) and Gram matrix !![1, 1; 0, 1] (uncorrected modeSum gives 5/6 in entry 0 on ![1, 1] while correctedAdjoints restores the two-sided inverse on Fin 2 -> C), and confirms modeKernel drops d = 0 via Lean's 0^(-1) = 0. |
