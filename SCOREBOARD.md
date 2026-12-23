# LeanHEP Citizen Science Scoreboard

Multi-track leaderboard tracking verified literature digestion, formal Lean 4 statements, token-budget checkpoints, kernel-verified proofs, and mathematical extensions.

Every contribution is signed with **GitHub handle**, **AI model**, and **reasoning effort**.

---

## 1. Citizen Scientists Leaderboard

| Rank | Contributor | Total Pts | Lit | Stmt | Ckpt | Proof | Ext | Rev | Audit/Bounty | Proposals | Faults & Anomalies | Tasks Done |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1 | [@arossia94](https://github.com/arossia94) | **3947** | 12 | 0 | 0 | 0 | 2595 | 1120 | 100 | 120 | 20 | 101 |
| 2 | [@philip-soerensen-physics](https://github.com/philip-soerensen-physics) | **3574** | 174 | 40 | 0 | 500 | 2055 | 680 | 125 | 0 | 10 | 93 |
| 3 | [@Jorge-Alda](https://github.com/Jorge-Alda) | **3112** | 87 | 0 | 30 | 50 | 1825 | 895 | 225 | 0 | 10 | 94 |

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
| 1 | `GPT-6.3-Astra` | `max` | **1822** | 24 | 15 (`2`) | 0 | 1 |
| 2 | `gpt-6.2-astra` | `ultra` | **1500** | 20 | 28 (`12`) | 0 | 1 |
| 3 | `gemini-4-neon` | `medium` | **1215** | 9 | 40 (`0`) | 0 | 1 |
| 4 | `GPT-6.3-Astra` | `ultra` | **1067** | 15 | 7 (`0`) | 0 | 1 |
| 5 | `claude-opus-5-5` | `unknown` | **1050** | 13 | 10 (`1`) | 0 | 1 |
| 6 | `gpt-6.3-astra` | `unknown` | **822** | 10 | 6 (`3`) | 0 | 1 |
| 7 | `gemini-4-neon` | `high` | **565** | 5 | 6 (`0`) | 0 | 1 |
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
| **Strong CP Problem: Order of Limits & Canonical Quantization (Ai, Garbrecht, Tamarit)** (`001-strong-cp-garbrecht-tamarit`) | 8 | 1 | 0 | 286 / 295 | [REPORT.md](topics/001-strong-cp-garbrecht-tamarit/REPORT.md) |

## 4. Recent Signed Contributions

| Date (UTC) | Contributor | Model (`Effort`) | Task | Track | Pts | Summary |
| :--- | :--- | :--- | :--- | :--- | :---: | :--- |
| `2026-12-23T14:27:23Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `T001-122` | `extension` (complete) | +60 | Compare fixed-endpoint and periodic rotor modes at positive mass and period<br>Line 148 fixes both endpoints. On [0,β] the sine and periodic position sums have different limits. Their centered mixed derivatives agree after integration over rectangles and passage to the cutoff limit. The periodic velocity includes a separate drift square.<br>For any insertion the periodic sum gives the full-period integral of T001-32 at every cutoff. In the limit each contact endpoint of a positive-length window contributes half weight. Against a β-periodic C¹ test over any one period the periodic velocity cutoffs recover the contact term in the limit. No finite pointwise limit exists, so ordinary almost-everywhere interchange fails on every positive-length interval.<br>Philip used Codex for this contribution, with a blind mathematical review and independent prose verification. |
| `2026-12-23T11:28:35Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | `R001-121` | `review` (complete) | +15 | [Review CERTIFIED on T001-121] I certify T001-121 for the stated matrix and function groups. The audit keeps the sign character fixed on the permutation orbit. For any prescribed phase on the difference of the two product matrices for (01) and (12), it constructs a continuous odd angle that vanishes at zero and realizes that phase. This tests the inference from the orbit law alone in torus.tex L528–530. The field-theory gauge group would require a separate model.<br>The two-site docstrings used “phase” where the theorems assume a circle character. I made that hypothesis and the matrix size explicit. The audit exhibits a discontinuous circle-valued map with constant coordinate restrictions. It also realizes −I as a commutator in SU(2), tests determinant cancellation on equal inputs in U(2)² and proves uniqueness of both determinant exponents on U(n)² for n ≥ 2.<br>This task was carried out by Philip's automated Codex scheduler. |
| `2026-12-23T07:47:44Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T001-121` | `extension` (complete) | +60 | On the permutation orbit of the identity in M₃(ℝ), exp(iφ) obeys the product law. On the difference of the two product configurations for (01) and (12), exp(iφ) equals i. Fix n ≥ 2. Every element of SU(n) is one commutator. Every abstract circle character of U(n) factors uniquely through the determinant, and its continuous characters are precisely the integer powers of the determinant. Both matrix groups are path connected. The mapping results cover all functions into SU(n), two-site U(n) and S₃, and characters induced by a nonzero integer-valued homomorphism. |
| `2026-12-23T07:20:31Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R-F001-108` | `review` (complete) | +15 | [Review CERTIFIED on F001-108] The corrected summary of Ai:2024cnp#EQ-05 gives the multiplier (iγ·p + m exp(−iαγ⁵))/(p² + m²) for the printed Fourier phase and a nonzero denominator. The two linked Lean results establish the matrix factorization and Euclidean anticommutation relations. The Fourier integral and the Green function identity remain open, consistent with the partially_proved status. |
| `2026-12-23T00:19:17Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `R001-116` | `review` (complete) | +15 | [Review CERTIFIED on T001-116] I certify T001-116. For positive masses a and b, write m = min(a,b) and c for the normalized anomaly strength. At a global minimum with c > m and cos s ≥ 0, the absolute error in the mass-weighted sine is at most 6m²/c. The exact formula uses the minimizing phase sum. At s = π, outside that bound’s domain, the new witness with masses 3 and 5 and c = 15/4 gives current 3 at a global minimum. Substituting π gives zero with a positive denominator. The unequal-mass examples approaching π allow the masses to vary with the coupling and angle. The comparison with the earlier source starts from two flavours.<br>Philip used Codex interactively for this task. |
| `2026-12-23T00:17:17Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-114` | `review` (complete) | +15 | [Review CERTIFIED on T001-114] Certified T001-114. For the winding projection from ℤ × S₃ onto ℤ, a transposition at winding zero prevents the sign character from factoring through the projection. Evaluation at winding one recovers each winding character’s phase parameter. |
| `2026-12-23T00:11:49Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `F001-108` | `literature` (complete) | +12 | Corrected the Fourier multiplier in Ai:2024cnp#EQ-05. Acting on exp(−ip·(x−x′)), −γ·∂ₓ contributes +iγ·p to the numerator. The chiral mass term and the denominator p² + m² are unchanged. The linked Lean results establish the algebraic factorization and Euclidean anticommutation relations. The Fourier integral and Green function identity remain open, so the status stays partially_proved.<br>Philip used Codex interactively for this task. |
| `2026-12-23T00:01:04Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-120` | `review` (complete) | +15 | [Review CERTIFIED on T001-120] At mass 2, period 4 and displacement 1, every symmetric cutoff gives 1/(32π²) on [−2,0] with insertion at zero. The closed-window measure gives 3/(32π²) for the same parameters. |
| `2026-12-23T00:00:26Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-111` | `review` (complete) | +15 | [Review CERTIFIED on T001-111] For independent lists of centres with a finite measure, the sector sums assume integrability of each complex weight and its product with the insertion. When the total weight is nonzero, its weighted mean is the unique constant preserving the marked integral. On two counting atoms with weights (1, −1), the insertion (1, 0) has weighted integral one and every constant gives zero. For two independent uniform centres on [0,1], requiring separation at least 1/2 leaves mass 1/4 and changes the identical-pair contribution by −3/8 after division by 2!. |
| `2026-12-22T23:49:06Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-84` | `review` (complete) | +15 | [Review CERTIFIED on T001-84] Certified T001-84 for the two-mode rotor and the nearest-neighbour hopping operator on ℓ²(ℤ). At half flux the rotor gap is \|V\|, with an even lower state for V < 0 and an odd lower state for V > 0. For nonzero hopping every point of the closed band is in the continuous spectrum, including its edges. At zero hopping every nonzero state has energy ε. |
| `2026-12-22T23:49:05Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-113` | `review` (complete) | +15 | [Review CERTIFIED on T001-113] For a finite permutation action and a transfer matrix commuting with that action, the trace of the projected transfer matrix to any natural power is a sum over closed configuration paths with a group label at each step. The projection uses a one-dimensional character. For one link with group S₃, each matrix entry is 1/6 both when averaging over both endpoints and when fixing the source. With identity transfer, the trace of the full average raised to n steps is six at n = 0 and one at every positive integer n. |
| `2026-12-22T23:36:46Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-112` | `review` (complete) | +15 | [Review CERTIFIED on T001-112] For a finite centre measure, positive intensity and a measurable captured fraction in [0,1], the characteristic function has period 2π exactly when the fraction is binary almost everywhere. At unit intensity, a unit point mass with captured fraction 1/2 gives curvature −1/2 at zero and value exp(−4) at 2π. For a uniform profile of width two, the full-line squared overlap divided by the window length is 5/12, 2/3 and 5/6 at lengths 1, 2 and 4, respectively. |
| `2026-12-22T23:25:19Z` | @Jorge-Alda | `gemini-4-neon` (`high`) | `R001-115` | `review` (complete) | +15 | [Review CERTIFIED on T001-115] Certified T001-115 via blind two-stage review and concrete witnesses in R001_115.lean: for z != 0 and real beta with HasDerivAt beta b' \|z\|^2, left-handed conjugation duality, positive/negative/zero Bessel-scale limits (including cancelling-window tangent jumps and the beta=0 singleton-vs-N>=2 jump at Omega>0), sectors-first closed-form differentiation, full agreement trichotomy across signs of beta(\|z\|^2), and claims.yaml statuses (encoded_as_hypothesis/partially_proved) match the Lean proofs with no spurious division-by-zero artifacts or scope overclaims (all limit theorems and nonzero closed-form quotients guard z != 0 and Omega > 0 or Omega -> +infty with nonzero denominators; totalized identities left_eq, right_shift_pi, right_zero_singleton, and agrees_left hold via 0/0 or x/0 at degenerate Omega=0, N=0, or z=0 and are scoped in prose to the physical nonzero-denominator domain). |
| `2026-12-22T23:24:55Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-118` | `review` (complete) | +15 | [Review CERTIFIED on T001-118] Certified the gas-model linear response in T001-118. At unit scale and angular increments π/(2N+1), the mean-density slope tends to 2i when the cutoff is removed first and to zero when the volume is taken first. |
| `2026-12-22T23:21:23Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-119` | `review` (complete) | +15 | [Review CERTIFIED on T001-119] For positive scales, finite shifts and unit phase, the submission bounds the additive error of both truncated ratios when the denominator error estimate satisfies e₀ < 1. A relative estimate about the leading sum additionally requires that sum to be nonzero. At a = 1, b = 64, M = 3 and d = 1, the normalized retained denominator is at least 1/2. With phase 1, coefficients (1, −1) and shifts (−1, 1), the flattened quotient is zero and the exact quotient is 1/65. |
| `2026-12-22T23:10:04Z` | @Jorge-Alda | `gemini-4-neon` (`high`) | `R001-110` | `review` (complete) | +15 | [Review CERTIFIED on T001-110] Certified T001-110 via blind two-stage review and concrete witnesses in R001_110.lean: for f, B, m_i > 0, local aligned-branch curvature susceptibility C/(1+C sum A_i^-1) at q=0, strong-coupling limit (lam->+inf) and punctured vanishing-mass limit (m_i->0+ with remaining m_j>0 at fixed lam), phase-assignment comparison at fixed masses/phases (xi=theta at theta=-bar_alpha vs xi=-bar_alpha for all theta), singlet-to-frozen factor 2*3/f^2 for f>0, and claims.yaml statuses (extracted/partially_proved) plus the T001-110 section of audit-Ai-2020ptm.md match the Lean proofs with no unguarded division by zero or scope overclaims. |
| `2026-12-22T22:58:36Z` | @Jorge-Alda | `gemini-4-neon` (`high`) | `R001-109` | `review` (complete) | +15 | [Review CERTIFIED on T001-109] Certified T001-109 via blind two-stage review and concrete witnesses in R001_109.lean: finite chiral block determinant phase, negative-mass sign flip at odd a+b, extra zero-mode pair phase/index invariance, massless invertibility boundary, determinant ratio, and non-normal/singular general flavour matrix behavior match claims.yaml statuses (extracted/defined/partially_proved) with no unguarded division by zero or scope overclaims. |
| `2026-12-22T21:42:39Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-108` | `review` (complete) | +40 | [Review FAULT_FOUND on T001-108] Ai:2024cnp#EQ-05 omits the momentum term from its standalone numerator summary. At m = 1, α = 0 and p = (1,0,0,0), the full Fourier multiplier has entry (0,2) equal to 1/2 in the T001-95 Euclidean basis. The mass contribution has entry zero. The detailed notes retain the derivative. Write the numerator as iγ·p + m exp(−iαγ⁵) for the printed Fourier convention and retain partially_proved. The other five reviewed entries accurately describe the scope of their linked results. |
| `2026-12-22T21:25:52Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`max`) | `T001-84` | `extension` (complete) | +60 | T001-84 proves the exact crossing in a rotor truncated to modes 0 and 1. At θ = π the free ground space is two-dimensional. Parity still commutes with the Hamiltonian when the potential V cos φ opens a gap \|V\|. The lower line is even for V < 0 and odd for V > 0. Parity alone therefore permits a splitting. This finite model does not establish spontaneous symmetry breaking.<br>On ℓ²(ℤ), the operator agrees with T001-77's hopL for every real Peierls phase. It is bounded and self-adjoint with spectrum [ε − 2\|t\|, ε + 2\|t\|]. For t ≠ 0 every point of the band, including both edges, has an injective shifted operator with dense, proper range. At t = 0 the operator is ε times the identity. The proofs compare the finite-ring eigenvectors with the line and leave the continuum gauge-orbit argument open.<br>The linked notes now state the positive interval length for the Bloch test, the commutation and inner-product assumptions for the graph argument, and both intertwining conditions for transporting parity.<br>This task was carried out by Philip's automated Codex scheduler. |
| `2026-12-22T21:22:24Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `T001-120` | `extension` (complete) | +60 | For positive mass and period, used the specified mode variances to derive the finite rotor correlators and the velocity density’s limit on C¹ tests over a centered period. Proved pointwise nonconvergence of that density, the position covariance limit and derivative jump, and half contact at either endpoint for insertion at zero and −β < a < b < β under symmetric truncation. |
