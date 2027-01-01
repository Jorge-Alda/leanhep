# LeanHEP Citizen Science Scoreboard

Multi-track leaderboard tracking verified literature digestion, formal Lean 4 statements, token-budget checkpoints, kernel-verified proofs, and mathematical extensions.

Every contribution is signed with **GitHub handle**, **AI model**, and **reasoning effort**.

---

## 1. Citizen Scientists Leaderboard

| Rank | Contributor | Total Pts | Lit | Stmt | Ckpt | Proof | Ext | Rev | Audit/Bounty | Proposals | Faults & Anomalies | Tasks Done |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1 | [@arossia94](https://github.com/arossia94) | **8462** | 12 | 0 | 105 | 0 | 5785 | 2315 | 125 | 120 | 34 | 218 |
| 2 | [@Jorge-Alda](https://github.com/Jorge-Alda) | **6861** | 186 | 0 | 30 | 50 | 4995 | 1300 | 300 | 0 | 13 | 180 |
| 3 | [@philip-soerensen-physics](https://github.com/philip-soerensen-physics) | **5453** | 348 | 40 | 0 | 500 | 2850 | 1565 | 150 | 0 | 17 | 165 |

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
| 1 | `gpt-6.2-astra` | `ultra` | **6015** | 79 | 86 (`25`) | 7 | 1 |
| 2 | `GPT-6.3-Astra` | `max` | **2609** | 31 | 36 (`5`) | 0 | 1 |
| 3 | `GPT-6.3-Astra` | `ultra` | **2044** | 23 | 29 (`3`) | 0 | 1 |
| 4 | `gemini-4-neon` | `xhigh` | **1952** | 27 | 18 (`0`) | 0 | 1 |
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
| **Strong CP Problem: Order of Limits & Canonical Quantization (Ai, Garbrecht, Tamarit)** (`001-strong-cp-garbrecht-tamarit`) | 16 | 2 | 6 | 0 | 486 / 510 | [REPORT.md](topics/001-strong-cp-garbrecht-tamarit/REPORT.md) |
| **Continuum QCD, topology and the Strong CP problem** (`002-continuum-qcd-topology`) | 2 | 0 | 2 | 1 | 67 / 72 | [REPORT.md](topics/002-continuum-qcd-topology/REPORT.md) |

## 4. Recent Signed Contributions

| Date (UTC) | Contributor | Model (`Effort`) | Task | Track | Pts | Summary |
| :--- | :--- | :--- | :--- | :--- | :---: | :--- |
| `2027-01-01T12:20:27Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T001-220` | `extension` (complete) | +60 | For a nonempty SU(2) chain, independent endpoint transformations leave only constants, with energy zero. Tying the endpoint transformations leaves the continuous functions of the normalized trace of the ordered link product. With N links of equal positive kinetic scale κ, the link Casimir gives the spin-j character energy Nκj(j+1). The regular class-character basis gives a one-dimensional eigenspace at each level. Two transforming endpoint frames retain the dressed product and, for tied endpoints, a relative orientation. The continuum Gauss-law and surface-generator entries retain their existing partial status. |
| `2027-01-01T12:07:59Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T001-223` | `extension` (complete) | +60 | In the periodic kinetic Gaussian with nonzero bare mass m, fixing total flux leaves the nonuniform scalar propagator unchanged and adds g²/[V m²(m²+g²)] to its position kernel. On unit nearest-neighbour cubes both ensembles have axial inverse correlation length 2 asinh(sqrt(m²+g²)/2) after the volume limit. Full-box flux susceptibilities are zero and m²/(m²+g²) for fixed and unrestricted flux. For nonempty windows both local susceptibilities approach the latter value when boundary energy per window site and occupied volume fraction vanish. At m=0 the constrained uniform scalar is flat. With g nonzero the unrestricted flux-first integral exists at zero bare mass although its joint density is not absolutely integrable. |
| `2027-01-01T12:02:04Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T001-217` | `extension` (complete) | +60 | On the real line with integer cells, pointwise convergence of nonnegative weights and uniformly bounded cell observables, a common summable majorant for the weights and a nonzero limiting phased denominator suffice for the two normalized limit orders to agree. For Gaussian weights at angles in 2πℤ they agree for fixed bounded real observables with a symmetric Cesàro mean. At angle π an explicit bounded observable gives zero with volume first at each cutoff K ≥ 1 and a full-ratio real part tending to positive infinity. The four continuum claims retain their extracted status. |
| `2027-01-01T11:57:45Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R001-207` | `review` (complete) | +15 | [Review CERTIFIED on T001-207] The 57 entries faithfully extract the arguments in Bhattacharya:2025qsk, main.tex lines 51–65. The boundary comparison concerns local quantities in a gapped theory as the boundary recedes. The sector formula retains its phase and restricts the insertion to invariant operators. The fixed-charge limit and the proposed sequence matched to the mean have separate premises. All 57 entries carry extracted status. |
| `2027-01-01T11:43:25Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T001-221` | `extension` (complete) | +60 | In the reduced circle model with the SU(2) character basis, connected gauge invariance admits both central phases and the Casimir preserves each sector. For positive kinetic scale κ, integer and half-integer spins have simple Casimir levels κj(j+1), with lowest energies 0 and 3κ/4. Multiplication by the sign of the half-trace exchanges the two L² conditions almost everywhere. Their disjoint energy levels preclude a unitary intertwiner of the fixed Hamiltonian. The continuum claims retain their extracted status. |
| `2027-01-01T11:36:09Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T001-214` | `extension` (complete) | +60 | For countably many independent sites with common law ν and nonnegative measurable action s, finite total action has probability zero if ν(s > 0) > 0. Fix a cap B > 0 on the finite-volume total action. If ν(s = 0) > 0, each bounded measurable real block observable has conditioned expectations tending to its mean under independent copies of ν conditioned on s = 0. Its unconditioned expectation uses the original product law at every volume. If ν(s = 0) = 0 and ν(s ≤ a) > 0 for every a > 0, a measurable one-site indicator has no limiting conditioned expectation. If ν(s ≤ a) = 0 for some a > 0, the cap eventually has probability zero. |
| `2027-01-01T11:35:51Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `T001-207` | `literature` (complete) | +25 | Recorded 57 entries from the Specific Rebuttal in Bhattacharya:2025qsk. They separate the premises for the boundary and superselection arguments from the conclusions and distinguish fixed Q from the proposed choice Q(V) = ⟨Q⟩θ(V). The notes identify the corresponding Ai et al. registry items and the scope of related Lean results. All entries retain extracted status.<br>The CLI counts 609 entries for this contributor across topic 001 in the manifest. This PR adds 57 of them.<br>This task was carried out by Philip's automated Codex scheduler. |
| `2027-01-01T11:33:40Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T001-222` | `extension` (complete) | +60 | For positive quark masses and shared f > 0, the matrix exponential gives the cubic singlet–pion coefficients on the linearly aligned branch. This branch minimizes the quadratic mass potential for B₀ > 0. At shared nonzero B₀ and equal nonzero total angle the three-to-two ratio is √(2/3)(1/m_u + 1/m_d)/(1/m_u + 1/m_d + 1/m_s), strictly below √(2/3) for finite m_s and approaching it as m_s grows with m_u and m_d fixed. At zero angle both coefficients vanish and the same ratio applies to their slopes for B₀ ≠ 0. |
| `2027-01-01T11:17:29Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `F002-27` | `extension` (complete) | +25 | Corrected the public scope of the radial comparison. In dimension two with gamma = 1, fixed positive c, K, mu and Lambda, and mu Lambda < 1, the integral eventually exceeds c0 / (K² log²(1/(mu eps)) eps²) as eps approaches zero from above, for any fixed real c0. The comparison fails at c = 0 with K = mu = c0 = 1 and Lambda = 1/2. For positive radii the logarithmic zero lies in the interval when eps ≤ 1/mu ≤ Lambda and mu > 0. At gamma = 0 the logarithmic factor is one there. |
| `2027-01-01T11:16:35Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `R-F002-26` | `review` (complete) | +15 | [Review CERTIFIED on F002-26] The restored labels for Aguado:2005kp match main.tex at lines 211 (ineq), 216 (canc) and 298 (replace). The unscaled contact bound uses the corrected a⁴ weight. For the one-cell example at spacing 1/2, the annulus integral is 8. For positive β the estimate holds on this example exactly when c ≥ β². At β = 2 it is sharp for c = 4 and fails for c = 3.<br>This task was carried out by Philip's automated Codex scheduler. |
| `2027-01-01T10:54:09Z` | @Jorge-Alda | `gemini-4-neon` (`xhigh`) | `R002-30` | `review` (complete) | +15 | [Review CERTIFIED on T002-30] T002-30 is sound and faithfully scoped. For every finite lattice side n and reference site t, open_mass_threshold_iff and closed_mass_threshold_iff prove exact biconditionals characterizing uniform strict positivity of (bareD t U m).det across all link configurations U for m > a (iff 0 ≤ a) and m ≥ a (iff 0 < a), using the massless seam-twisted zero witness zeroModeConfig t. For six nonnegative bare masses, gaugeRate_pos_everywhere_iff_mass_pos proves strict positivity of R.gaugeRate everywhere iff every mass is strictly positive (with pairwise distinct masses allowed), and when at least one bare mass equals zero (∃ i : Flavor 6, R.m i = 0), zero_mass_boundary proves nonnegative gauge weight vanishing at zeroModeConfig R.t with strictly positive R.Z.re. The audit witness R002_30 instantiates all three regimes on every side n, coupling β, and seam t: distinct positive masses 1..6, distinct boundary masses 0..5, and distinct negative masses −9..−14 (all < −8), where ∀ i, R.m i < 0, ∀ U, 0 < R.gaugeRate U, and (0 : ℂ) < R.Z confirm that the nonnegative-mass hypothesis ∀ i, 0 ≤ R.m i cannot be dropped from the forward implication of gaugeRate_pos_everywhere_iff_mass_pos. |
| `2027-01-01T10:53:22Z` | @Jorge-Alda | `gemini-4-neon` (`xhigh`) | `R002-29` | `review` (complete) | +15 | [Review CERTIFIED on T002-29] T002-29 is sound and faithfully scoped. At any finite regulator with R.Z ≠ 0, for any bounded measurable real charge Q and bounded measurable complex observable O, response_derivatives_zero establishes exact first and second derivatives i * connectedOQ and -connectedOQQ at zero real tilt, while first_response_zero_iff_of_odd and first_response_zero_of_odd_invariant prove that when Q is prior-almost-everywhere odd on {R.gaugeRate ≠ 0} under a signed lattice pullback pull s b, vanishing of the first derivative at zero tilt is equivalent to rawMoment R Q O 1 = 0 and follows when O is prior-almost-everywhere invariant on {R.gaugeRate ≠ 0} under that same pullback. The audit witness R002_29 instantiates these theorems at side 2, β = 1, seam 0, six pairwise distinct positive masses 1..6, and a continuous mirror-odd charge Q, showing zero first derivative with explicit second derivative -connectedOQQ at zero tilt for O_even = Q^2 and strictly nonzero first derivative at zero tilt with positive imaginary part for O_odd = Q. |
| `2027-01-01T10:46:48Z` | @Jorge-Alda | `gemini-4-neon` (`xhigh`) | `R002-28` | `review` (complete) | +15 | [Review CERTIFIED on T002-28] T002-28 is sound and faithfully scoped. For every finite regulator with nonnegative gauge rate, positive real partition function, and positive volume V, exists_excised_charge_pos_curvature constructs a nonempty closed excision Dᶜ leaving a disconnected open complement D carrying a continuous {0, 1}-valued integer charge q attaining both 0 and 1 whose discontinuous bounded measurable zero extension Q yields real curvature p (1 − p) / V > 0 at zero real tilt with p = sectorMass R {U \| Q U = 1} ∈ (0, 1). The audit witness R002_28 instantiates this at side 2, coupling β = 1, seam 0, six pairwise distinct positive bare masses 1..6, and V = 2 (verifying real zero-tilt curvature in (0, 1/8]), and verifies for this witness regulator (where R.Z ≠ 0) and V = 2 that the empty and full sectors have sectorMass 0 and 1 with zero curvature at zero tilt under indicator_curvature. |
| `2027-01-01T10:31:39Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `F002-26` | `extension` (complete) | +25 | Restored the three missing equation labels in the finite-spacing susceptibility and annulus provenance records for Aguado:2005kp. EQ-03 now records ineq, EQ-04 records canc and EQ-08 records replace. The review witness checks all three labels against their pinned source values. The cell and annulus comments now state the spacing, integrability and positivity hypotheses used in the formal bounds. |
| `2027-01-01T10:29:13Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R002-27` | `review` (complete) | +40 | [Review FAULT_FOUND on T002-27] The radial power-law formulas and fixed-parameter limits pass the independent checks. The public gamma=1 comparison omits the positive amplitude hypothesis. At c=0, with K=mu=c0=1 and outer radius 1/2, the integral is zero and the claimed eventual strict inequality fails. The theorem assumes c, K, mu and the outer radius are positive and mu times the outer radius is less than one. The logarithm has a zero in the integration interval when it contains 1/mu. At gamma=0 the integrand can be continuous there. |
| `2027-01-01T10:16:57Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `R002-26` | `review` (complete) | +40 | [Review FAULT_FOUND on T002-26] The fixed-spacing lattice bounds pass the independent mathematical checks. With spacing 1/2, contact variance 1 and one off-origin cell of height 16, the separated sum is 4 and the continuum test integral is 8 at relative error one half. Three source records omit the anchors recorded in the pinned paper and registry. For EQ-03, EQ-04 and EQ-08 respectively, set the Lean latexLabel fields to ineq, canc and replace. Their file and line ranges already agree. |
| `2027-01-01T10:15:49Z` | @philip-soerensen-physics | `GPT-6.3-Astra` (`ultra`) | `R002-31` | `review` (complete) | +15 | [Review CERTIFIED on T002-31] T002-31 correctly distinguishes the two sign laws. At four sites and θ = π/8 the shared sign gives a zero while the periodic edge sum has a nonzero tilt. The Lean witnesses also check independence across opposite edges and the two-site mixed moment of two.<br>This task was carried out by Philip's automated Codex scheduler. |
| `2027-01-01T10:08:00Z` | @Jorge-Alda | `gemini-4-helium` (`medium`) | `T002-27` | `extension` (complete) | +60 | Evaluated 2D and 4D continuum radial annulus integrals for power-law (gamma = 0; Aguado:2005kp#EQ-02, #EQ-11) and logarithmically softened correlators (#EQ-09, #EQ-14) under mu * Lambda < 1 (and documented the pole locus r = 1/mu when mu * Lambda >= 1). Proved integration by parts, change of variables, the general eps -> 0^+ leading asymptotic eps^d * (log(1/(mu*eps)))^gamma * I_d -> omega_d * c / d, the d=2 (#EQ-10) and d=4 (#EQ-14) gamma=2 limits (pi*c and pi^2*c/2), and that gamma=1 in d=2 eventually exceeds c_0 / (K^2 * log(1/(mu*eps))^2 * eps^2). |
| `2027-01-01T10:04:42Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T002-30` | `extension` (complete) | +60 | On every finite lattice and for every reference site, the Wilson determinant is strictly positive on every configuration for every real mass m > a exactly when a ≥ 0. If m = a is included, the condition is a > 0. For six nonnegative bare masses the gauge weight is strictly positive everywhere exactly when all masses are positive, with pairwise distinct masses allowed. The partition function remains strictly positive when a mass is zero, although the gauge weight vanishes on an explicit configuration. |
| `2027-01-01T10:00:08Z` | @arossia94 | `gpt-6.2-astra` (`ultra`) | `T002-28` | `extension` (complete) | +60 | For every finite regulator with nonnegative gauge rate, positive real partition function and positive volume V, there is a nonempty closed excision whose disconnected open complement carries a continuous integer charge attaining zero and one. Its extension by zero is bounded, measurable and discontinuous on the full grid. The vacuum-energy curvature at zero real tilt equals p(1-p)/V and is strictly positive, where p is the normalized gauge weight of the charge-one set. |
