# Formalization Backlog — Topic 001 (`001-strong-cp-garbrecht-tamarit`)

This document permanently records the triage of all unformalized `claim`, `equation`, and `definition` entries extracted into `literature/*/claims.yaml` after the completion of Wave 1–3 tasks (`T001-01`–`T001-33`, `F001-17`).

It is stored under `notes/` so it is never overwritten when `./leanhep-cli report` regenerates `REPORT.md`.

**Status on 2027-01-01:** every task through `T001-206` and every fix and review is completed (snapshot `9d82f636`). Headings and labels such as "newly seeded" for earlier waves describe the state when each entry was written. Completed waves are summarized below: [12](#wave-12), [13](#wave-13), [14](#wave-14), [15](#wave-15), [16](#wave-16), [17](#wave-17), [18](#wave-18), [19](#wave-19) and [20](#wave-20). **[Wave 21](#wave-21)** (`T001-207`–`T001-225`) is open; its literature tasks come first. The audits are [`formalization-audit-T001-178-206.md`](../reports/formalization-audit-T001-178-206.md) (Waves 18 to 20) and [`formalization-audit-T001-153-177.md`](../reports/formalization-audit-T001-153-177.md) (Waves 16 and 17). `ANOM-001-24` was approved on 2027-01-01 as `T001-226`.

---

## Tier 1 — Completed / Submitted (`T001-34`–`T001-64`, `T001-69`–`T001-74`, `T001-79`–`T001-81`, `T001-92`–`T001-97`) & Newly Seeded (`T001-86`–`T001-87`, `T001-98`–`T001-104`, `T001-108`, `T001-110`, `T001-114`–`T001-119`, `T001-130`, `T001-132`, `T001-134`–`T001-135`, `T001-138`, `T001-140`, `T001-142`–`T001-143`, `T001-146`–`T001-151`)

Directly formalizable algebraic, analytic, and operator-theoretic targets:

### Completed & Submitted Tier 1 Tasks

| Task | Claim IDs | Scope |
| :--- | :--- | :--- |
| [`T001-34`](../tasks/T001-34.yaml) | `Ai:2025quf#EQ-04`, `#EQ-05`, `#EQ-09`, `#EQ-10`, `#ASSUMP-03` | $U(1)_A$ spurion invariance classification of $\xi(\theta, \bar\alpha)$ and basis-rotation consistency *(completed; followed up by `T001-44`, `T001-46`)*. |
| [`T001-35`](../tasks/T001-35.yaml) | `Ai:2025quf#EQ-07`, `#EQ-08`, `#CLAIM-01`, `#CLAIM-02` | Exact $2\times 2$ chiral field-redefinition algebra for $c_1$, $c_2$, $c_3$ nucleon–pion couplings *(completed; followed up by `T001-45`, `T001-47`)*. |
| [`T001-36`](../tasks/T001-36.yaml) | `Ai:2024cnp#EQ-10`, `#ASSUMP-05` | Classification of multiplicative sector weights $f : \mathbb{Z} \to \mathbb{C}$ with and without $|f| = 1$ *(completed; followed up by `T001-48` / `F001-48`, certified by `R-F001-48`)*. |
| [`T001-37`](../tasks/T001-37.yaml) | `Ai:2022htq#EQ-02`, `Ai:2024cnp#EQ-14` | Fourier generating-function classification of parity-even subvolume-convolution solutions vs modified-Bessel uniqueness *(completed via `F001-37`; followed up by `T001-42`)*. |
| [`T001-38`](../tasks/T001-38.yaml) | `Ai:2024vfa#EQ-08`, `#EQ-10`, `#EQ-12`–`#EQ-14`, `Ai:2024cnp#EQ-16` | Abstract momentum-shift unitary conjugation, covariant gauge-derivative equivalence, and Bloch winding transformation *(completed; followed up by `T001-49`, `T001-50`)*. |
| [`T001-39`](../tasks/T001-39.yaml) | `Ai:2024vfa#CLAIM-03` | Kernel preservation under commuting evolution $[H, Q_i] = 0$ and counterexample with nonzero surface term $S$ *(completed; followed up by `T001-41`, `T001-43`, `T001-51`, `T001-53`, `T001-54`)*. |
| [`T001-40`](../tasks/T001-40.yaml) | `Ai:2024cnp#CLAIM-05` | Rotor lifted-displacement winding cosets $\phi_f - \phi_i + 2\pi\mathbb{Z}$ vs unconstrained open-boundary flux *(completed; followed up by `T001-52`)*. |
| [`T001-55`](../tasks/T001-55.yaml) | `Ai:2022htq#EQ-02`, `Ai:2024cnp#EQ-14`, `#ASSUMP-06` | Derive the pure first-harmonic generator $h(\phi) = 2\beta\cos\phi$ directly from the small-volume sector ansatz `eq:Ansatz0` and test dropping evenness in $\Omega$ at $n = 0$ *(completed; certified by `R001-55`; followed up by `T001-60`)*. |
| [`T001-60`](../tasks/T001-60.yaml) | `Ai:2022htq#EQ-02`, `Ai:2024cnp#EQ-14`, `#ASSUMP-06` | Bidirectional Bessel characterization (`bessel_iff`), `WeakAnsatz` degeneracy for `exp(cΩ) I_n(2βΩ)`, and complex `twoMode` classification with `phase_form_iff` *(completed; followed up by `T001-70`)*. |
| [`T001-61`](../tasks/T001-61.yaml) | `Ai:2024cnp#EQ-08`, `#EQ-09`, `#EQ-11`, `#EQ-12`, `#EQ-13`, `Ai:2025quf#EQ-11` | Concrete `BesselKernel.besselKernel : ChargeCutoff.Kernel` instantiation from `T001_42.besselI` discharging the abstract kernel parameter across `T001-28` and `T001-56` *(completed; continuum instanton derivation remains in Tier 3A/3B)*. |
| [`T001-62`](../tasks/T001-62.yaml) | `Ai:2024cnp#EQ-12`, `#EQ-13`, `Ai:2025quf#EQ-11` | General finitely-supported local-data moment classification for `EQ-12` at odd roots of unity and vanishing local denominators *(completed; certified by `R001-62`; followed up by `T001-71`)*. |
| [`T001-63`](../tasks/T001-63.yaml) | `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03` | Large-window, growing-window, and outer-cutoff $N \to \infty$ limits of rotor local/global susceptibility and unified order-of-limits contrasts *(completed; certified by `R001-63`; followed up by `T001-72`)*. |
| [`T001-64`](../tasks/T001-64.yaml) | `Ai:2024cnp#EQ-10`, `#ASSUMP-05` | Nonnegative finite and $\ell^1(\mathbb{Z})$ exterior cluster-cancellation classification *(completed; certified by `R001-64`; followed up by `T001-73`)*. |
| [`T001-69`](../tasks/T001-69.yaml) | `Ai:2022htq#EQ-02`, `#EQ-03`, `#LIMIT-03` | Asymptotic zero location $a_M$, ray classification along $x = \lambda M$ with uniform-in-$M$ error bounds, and $O(1)$ transition scaling for finite Bessel sums at phase $\pi$ *(promoted from `ANOM-001-10`; completed; certified by `R001-69`; followed up by `T001-74`)*. |
| [`T001-70`](../tasks/T001-70.yaml) | `Ai:2022htq#EQ-01`, `#EQ-02`, `Ai:2024cnp#EQ-14`, `#ASSUMP-06` | Linear-in-$\Omega$ bidirectional characterization (`expTwoMode_iff`, `expBessel_iff`) and `PhaseFactorizedSectorModel` bridge *(completed; certified by `R001-70`; continuum instanton derivation remains in Tier 3A)*. |
| [`T001-71`](../tasks/T001-71.yaml) / [`F001-71`](../tasks/F001-71.yaml) | `Ai:2024cnp#EQ-12`, `#EQ-13`, `Ai:2025quf#EQ-11` | Second-order $O(x^{-2})$ `besselKernel` asymptotics, double-zero cancellation classification (`C0 = C1 = 0 != C2`), and $\ell^1$ `HasMoment1` dichotomy *(fix `F001-71` merged, `R-F001-71` open; continuum path-integral factorization remains in Tier 3B)*. |
| [`T001-72`](../tasks/T001-72.yaml) / [`F001-72`](../tasks/F001-72.yaml) | `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03` | Degenerate half-shift ($s \in \mathbb{Z}+\tfrac{1}{2}$) full-sum zero vs symmetric-window contrast, integer-twist joint $(N, \beta)$ scaling, sub-cubic half-integer slow scaling, and fixed-cutoff $t = 1/3$ contrast *(fix `F001-72` merged, `R-F001-72` open; followed up by `T001-79`)*. |
| [`T001-73`](../tasks/T001-73.yaml) | `Ai:2024cnp#EQ-10`, `#ASSUMP-05` | Real-charge cluster cancellation (positive finite tests, continuity-at-0 characterization, discontinuous Hamel counterexample) and coupled $\ell^1(\mathbb{Z})$ classification *(completed; certified by `R001-73`; followed up by `T001-80`)*. |
| [`T001-74`](../tasks/T001-74.yaml) | `Ai:2022htq#EQ-02`, `#EQ-03`, `#LIMIT-03` | General-phase $\theta \in (-\pi, \pi]$ ray rate $\Phi(y) - (1+\cos\theta)y$, $\pi/3$ tail-cancellation blowup subsequence, and exact $O(1)$ constant `constantStar` at $\theta = \pi$ *(completed; certified by `R001-74`; followed up by `T001-81`)*. |
| [`T001-79`](../tasks/T001-79.yaml) / [`F001-79`](../tasks/F001-79.yaml) | `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03` | Half-twist slow/intermediate/fast ($N/\beta \to 0$ vs $N/\beta \ge \kappa > \frac{1}{4\pi m}$) joint scaling and unbounded bounded-away/cancelling non-integer cutoff classification at $s = 0$ *(fix `F001-79` merged, `R-F001-79` open; remaining gaps moved to `1N`)*. |
| [`T001-80`](../tasks/T001-80.yaml) / [`F001-80`](../tasks/F001-80.yaml) | `Ai:2024cnp#EQ-10`, `#ASSUMP-05` | Steinhaus measurability, local-boundedness/positive-measure sector regularity, and coupled $\ell^1(\mathbb{Z})$ distinct-exterior witness *(Borel-vs-Lebesgue fix `F001-80` open from `R001-80`; continuum cluster decomposition remains in Tier 3B)*. |
| [`T001-81`](../tasks/T001-81.yaml) | `Ai:2022htq#EQ-02`, `#EQ-03`, `#LIMIT-03` | Exact partition zeros off $\pi\mathbb{Z}$ ($\pi/2$ mod-4, $M=1$ obtuse, $\pi/3$ two-zero witness), full supercritical ray non-convergence off $\pi\mathbb{Z}$, and `0.58251 < constantStar < 0.58283` *(merged, `R001-81` open; remaining gap moved to `1O`)*. |
| [`T001-92`](../tasks/T001-92.yaml) | `Ai:2020ptm#EQ-19` | Conditioned Poisson–Bessel moments, exact relative variance and its fixed-charge asymptotics *(completed; growing charge moved to `1R`)*. |
| [`T001-93`](../tasks/T001-93.yaml) / [`F001-93`](../tasks/F001-93.yaml) | `Ai:2020ptm#EQ-16`, `#EQ-17`, `#LIMIT-04` | Upper bound on the Bessel tail, exact addition formula and a criterion for all fixed-shift Bessel ratios to tend to one *(completed via `F001-93`; tail rate moved to `1P`)*. |
| [`T001-94`](../tasks/T001-94.yaml) / [`F001-94`](../tasks/F001-94.yaml) | `Ai:2020ptm#EQ-35`, `#EQ-36`, `#LIMIT-09` | $4\times4$ Dirac eigenvectors, Gram matrix, Jordan blocks and inverse away from the pole *(completed via `F001-94`; position-space propagator remains in Tier 3D)*. |
| [`T001-95`](../tasks/T001-95.yaml) / [`F001-95`](../tasks/F001-95.yaml) | `Ai:2020ptm#EQ-23`, `#EQ-25` | Complex-mass $2\times2$ block, orthonormal basis and curvature term of the squared Dirac operator *(completed via `F001-95`; mode expansion and continuum spectrum remain in Tier 3D)*. |
| [`T001-96`](../tasks/T001-96.yaml) | `Ai:2020ptm#EXT-01`, `#EQ-29`, `#EQ-30` | Three-flavour singlet curvature and stationarity equations for diagonal fields *(completed; stability moved to `1Q`, couplings to `1U`)*. |
| [`T001-97`](../tasks/T001-97.yaml) / [`F001-97`](../tasks/F001-97.yaml) / [`F-F001-97`](../tasks/F-F001-97.yaml) | `Ai:2020ptm#EQ-04`, `#EQ-10`, `#EQ-13`, `#LIMIT-02`, `#DEF-04` | Index range of the Taylor coefficients, Bessel ratio limits in complex directions, truncated phase sums and sign checks *(fix `F-F001-97` merged, `R-F-F001-97` open; correlator moved to `1S`)*. |

### Newly Seeded Tier 1 Formalization Gaps (Wave 9 — `T001-86`–`T001-87`)

#### 1N. Half-Twist Linear-Slope Threshold ($0 < \rho \le \frac{1}{4\pi m}$), Near-Cancelling Irrational Paths & Nonzero Shift ($s \neq 0$) in Joint Rotor Scaling ([`T001-86`](../tasks/T001-86.yaml)) *(gap from `T001-79` / `R001-79` / `F001-79`)*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03`
- **Proposed open-outcome formalization:** Close the three open regimes explicitly flagged in `R001-79` and `F001-79`: (i) at half-integer twist $t = 1/2, s = 0$ along linear-in-$\beta$ cutoffs $N(\beta) = \lfloor \rho \beta \rfloor$ with $0 < \rho \le \frac{1}{4\pi m}$, determine the exact critical slope $\rho_*(m)$ separating positive vs negative divergence of $\mathrm{Re}\,\chi_{\mathrm{glob}}$ (and whether $1/(4\pi m)$ is sharp or the sign flip / transition occurs earlier, including parity sensitivity); (ii) for irrational $t$ along near-cancelling Diophantine paths $|\sin(\pi t(2N(\beta)+1))| \to 0$ violating `T001-79`'s uniform gap $\delta > 0$, classify convergence vs divergence of $\chi_{\mathrm{glob}}$ and $\chi_{\mathrm{loc}}$; and (iii) extend the joint $(N, \beta)$ scaling classification to general nonzero shifts $s \notin \mathbb{Z} + \frac{1}{2}$.

#### 1O. Asymptotic Zero Locations & $O(1)$ Transition Scaling of Finite Bessel Sums at $\theta = \pi/2$ and General Non-$\pi$ Phases ([`T001-87`](../tasks/T001-87.yaml)) *(gap from `T001-81`)*
- **Claims (`partially_proved` / `extended`):** `Ai:2022htq#EQ-02`, `#EQ-03`, `#LIMIT-03`
- **Proposed open-outcome formalization:** Extend `T001-81` (which proved exact positive zeros of $Z_M(\pi/2, x)$ for $M \equiv 2, 3 \pmod 4$ and none for $M \equiv 0, 1 \pmod 4$) to determine the asymptotic location $a_M(\pi/2)$ of the zeros along the critical curve $x = \lambda_*(\pi/2) M$ (including leading slope, logarithmic correction, and uniqueness per cutoff), and classify the $O(1)$ transition profile of `rightInsertion` around $x = a_M(\pi/2) + u$ across residue classes $M \bmod 4$ (comparing with `T001-69`'s phase-$\pi$ parity transition).

#### Candidate links to existing Lean results for `Ai:2020ptm`

When Wave 10 was seeded, these items had no Lean link in the `Ai:2020ptm` registry. The candidates include results from companion papers and from this paper. [`T001-101`](../tasks/T001-101.yaml) checks each candidate and records the differences in hypotheses and conventions.

| Claim IDs | Lean result | What remains |
| :--- | :--- | :--- |
| `Ai:2020ptm#EQ-03`, `#EQ-06` | Bessel form of the fixed-charge instanton sums at real argument (`T001-92`) | Complex argument for one flavour (`1S`), the multi-flavour phase convention and the instanton derivation (Tier 3D) |
| `Ai:2020ptm#EQ-07` | [T001-107](../../../LeanHEP/Topics/StrongCP/Extensions/T001_107.lean) gives the finite-argument sum for complex arguments and the normalized joint and iterated limits on $2\pi$-periodic $C^1$ tests on fixed rays off the imaginary axis. | A ratio of two sector sums requires separate denominator control. |
| `Ai:2020ptm#EQ-08`, `#EQ-09`, `#EQ-11` | Equivalence of the real and phase-weighted convolution laws (`T001-05`, `T001-18`), Bessel weights under a small-volume ansatz and regularity hypotheses (`T001-42`, `T001-55`), and the Bessel addition formula (`T001-61`) | Path-integral origin of the law (Tier 3D) |
| `Ai:2020ptm#EQ-12`, `#EQ-13`, `#CLAIM-02` | Mass derivative of the finite sum and exact criterion for the volume-first limit (`T001-27`) | Explicit result for the left-handed condensate |
| `Ai:2020ptm#EQ-14` | Exterior removal with specified cutoffs and denominator conditions, including counterexamples at cancelling phases (`T001-28`, `T001-56`, `T001-61`, `T001-62`) | Path-integral factorization (Tier 3D) |
| `Ai:2020ptm#EQ-15`, `#EQ-17`, `#CLAIM-03` | Exact sum over all local charges $k\in\mathbb Z$ for finitely many operator shifts $m_r$, with convergence for $X=\kappa(\Omega_1+\Omega_2)\to\infty$ and $\lvert d\rvert/X\to0$ (`T001-93`) | Quantitative bound for the cutoff approximation in `#EQ-17` |
| `Ai:2020ptm#EQ-33`, `#EQ-34`, `#CLAIM-07` | Momentum shift, rephasing and Bloch condition in an abstract algebra (`T001-38`, `T001-49`, `T001-50`) | Gauge-field operators and domains (Tier 3D) |

The distributional argument in [ANOM-001-17](ANOM-001-17.md) for `#EQ-07` is now formalized. The left-handed condensate needs a separate conjugation argument. For quantitative errors in `#EQ-17`, see the moving-cutoff results in [T001-98](../../../LeanHEP/Topics/StrongCP/Extensions/T001_98.lean).

### Newly Seeded Tier 1 Formalization Gaps (Wave 10 — `T001-98`–`T001-100`, `T001-102`–`T001-104`)

#### 1P. Bessel Tails at a Cutoff Growing with the Argument ([`T001-98`](../tasks/T001-98.yaml)) *(gap from `T001-93`)*
- **Claims (`extracted`):** `Ai:2020ptm#EQ-16`, `#EQ-17`, `#LIMIT-04`
- **Proposed open-outcome formalization:** For $M/x \to A$, determine the exponential rate of $\sum_{k \ge M} I_k(2x)$ and the values of $A$ for which the printed estimate bounds the tail. Check the index error in the finite-volume bound.

#### 1Q. Stability of the Three-Flavour Vacuum with Quark Masses ([`T001-99`](../tasks/T001-99.yaml)) *(gap from `T001-91` / `T001-96`)*
- **Claims (`extracted`):** `Ai:2020ptm#ASSUMP-11`, `#EQ-29`, `#EQ-30`
- **Proposed open-outcome formalization:** Determine when a stationary point of the chiral potential has a positive Hessian, in diagonal and off-diagonal directions, and how this relates to local minimality.

#### 1R. Instanton-Number Fluctuations at Growing Charge ([`T001-100`](../tasks/T001-100.yaml)) *(gap from `T001-92`)*
- **Claims (`partially_proved`):** `Ai:2020ptm#EQ-19`
- **Proposed open-outcome formalization:** For $\Delta m/(\kappa\Omega) \to a$, determine whether the rescaled relative variance converges and identify the sequences for which the fixed-charge behaviour persists.

#### 1S. Fermion Correlator Under Both Limit Orders ([`T001-102`](../tasks/T001-102.yaml)) *(gap from `T001-92` / `T001-97`)*
- `Ai:2020ptm#EQ-02`, `#EQ-03`, `#EQ-04`, `#EQ-05` and `#CLAIM-01` are `partially_proved`.
- [The correlator calculation](../../../LeanHEP/Topics/StrongCP/Extensions/T001_102.lean) assumes the instanton-gas sums and scalar coefficients. It treats both orders of limits, including cancellation at exceptional angles, and tests for a common chiral rotation. Effective-operator matching remains a hypothesis.

#### 1T. Subvolume, Fixed-Sector and Global Susceptibility ([`T001-103`](../tasks/T001-103.yaml)) *(gap from `T001-61` / `T001-92`)*
- `Ai:2020ptm#EQ-18` is `partially_proved`, `#DEF-03` is `defined` and `#LIMIT-05` is `encoded_as_hypothesis`.
- [The dilute-gas calculation](../../../LeanHEP/Topics/StrongCP/Extensions/T001_103.lean) assumes the weights and charge identification. For $\kappa>0$ and positive volumes the unrestricted susceptibility at the reference angle is $2\kappa$. The same value holds in a fixed subvolume as the complement grows at fixed total charge. The global volume-first result at the reference angle is zero. At general fixed phase, any cancelling symmetric phase sum gives a raw second moment per volume tending to $-4\kappa$ at that cutoff and prevents the outer limit.

#### 1U. CP-Odd Meson and Nucleon Couplings ([`T001-104`](../tasks/T001-104.yaml)) *(gap from `T001-35` / `T001-47` / `T001-96`)*
- **Claims (`extracted`):** `Ai:2020ptm#EQ-29`, `#EQ-30`, `#EQ-31`, `#LIMIT-08`, `#CLAIM-05`
- **Proposed open-outcome formalization:** Expand the mass term to third order about a diagonal vacuum. Compare finite anomaly coupling with the large-coupling approximation. Determine the meson and nucleon coefficients and when the CP-odd terms in this expansion vanish. The step to an electric dipole moment stays outside.

### Newly Seeded Tier 1 Formalization Gaps (Wave 11 — `T001-108`, `T001-110`, `T001-114`–`T001-119`)

These come from the registry audit of 2026-12-22.

#### 1V. Lean Links Missing After Wave 10 ([`T001-108`](../tasks/T001-108.yaml)) *(uses `T001-27` / `T001-94` / `T001-95` / `T001-102`)*
- **Claims:** `Ai:2024cnp#EQ-05`, `#EQ-06`, `#ASSUMP-02`, `Ai:2020ptm#LIMIT-02`, `#EQ-35`, `#EQ-36`
- **Proposed work:** Bookkeeping only. Compare each item with the existing theorem that may cover part of it, record the differences in hypotheses and conventions, and reassess its status.

#### 1W. Vacuum-Energy Curvature and the $\eta^\prime$ Mass in the Chiral Potential ([`T001-110`](../tasks/T001-110.yaml)) *(gap from `T001-96` / `T001-99` / `T001-104`)*
- **Claims:** `Ai:2020ptm#CLAIM-04`, `#EQ-29`, `Ai:2025quf#EQ-05`
- **Proposed open-outcome formalization:** Compute the second derivative of the minimized potential in $\xi$ at an aligned vacuum, with and without quark masses, and relate it to the singlet mass coefficient. Determine the $\theta$ dependence of the vacuum energy under each phase assignment. The step from the instanton gas to $|\lambda|$ stays an input.

#### 1X. Phase Characters of Non-Abelian Groups ([`T001-114`](../tasks/T001-114.yaml)) *(gap from `T001-38` / `T001-50`)*
- **Claims:** `Ai:2024vfa#ASSUMP-10`, `#LIMIT-04`
- **Proposed open-outcome formalization:** Determine the homomorphisms into $U(1)$ for $SU(2)$, $U(2)$, a finite non-Abelian group and a group with a winding quotient. State which hypothesis is needed for the inference at `torus.tex` L531.

#### 1Y. Left-Handed and Sectors-First Chiral Condensates ([`T001-115`](../tasks/T001-115.yaml)) *(gap from `T001-27`)*
- **Claims:** `Ai:2020ptm#EQ-12`, `#EQ-13`, `#ASSUMP-08`, `#CLAIM-02`
- **Proposed open-outcome formalization:** Extend the right-handed result of `T001-27` to the conjugate derivative, to the sum over all sectors at finite volume, and to $\beta\le 0$. Determine where the two orders of limits agree.

#### 1Z. Error of the Two-Flavour Vacuum Formula at Finite $|\lambda|$ ([`T001-116`](../tasks/T001-116.yaml)) *(gap from `T001-17` / `T001-104`)*
- **Claims:** `Ai:2025quf#EQ-06`, `#LIMIT-01`, `Ai:2020ptm#EQ-30`, `#LIMIT-08`
- **Proposed open-outcome formalization:** Compare exact stationary points or global minima of the two-flavour potential with the printed sine formula at finite coupling. Determine where the error is uniform and how it behaves as the masses become equal near the exceptional angle.

#### 1AA. Winding Density for Both Signs and the Reversed Limit ([`T001-117`](../tasks/T001-117.yaml)) *(gap from `T001-09` / `T001-103`)*
- **Claims:** `Ai:2024cnp#CLAIM-01`
- **Proposed open-outcome formalization:** Complete the positive-winding result of `T001-09` with negative winding, the reversed order and joint limits. Compare with the weighted mean winding density in the dilute-gas model.

#### 1AB. Linear Response of the Mean Charge ([`T001-118`](../tasks/T001-118.yaml)) *(gap from `T001-103`)*
- **Claims:** `Ai:2020ptm#LIMIT-06`
- **Proposed open-outcome formalization:** Prove or bound the expansion of $\langle\Delta n\rangle/\Omega$ about the reference angle at finite volume, and determine what remains of it when the volume limit is taken at fixed cutoff.

#### 1AC. Quotient Error for the Truncated Fixed-Sector Average ([`T001-119`](../tasks/T001-119.yaml)) *(gap from `T001-93` / `T001-98`)*
- **Claims:** `Ai:2020ptm#EQ-17`, `#LIMIT-04`, `#CLAIM-03`
- **Proposed open-outcome formalization:** Combine the single-factor and tail bounds of `T001-98` with the exact addition formula of `T001-93` into a bound for the full ratio. Determine when a relative error bound is possible.

### Newly Seeded Tier 1 Formalization Gaps (Wave 13 — `T001-130`, `T001-132`, `T001-134`–`T001-135`)

These come from the audit of Wave 12 on 2026-12-24.

#### 1AD. Regulator Tilt Tied to the Volume ([`T001-130`](../tasks/T001-130.yaml)) *(gap from `T001-107` / `T001-125`; completed)*
- **Claims:** `Ai:2020ptm#EQ-07`, `#ASSUMP-04`, `#LIMIT-02`
- **Proposed open-outcome formalization:** Let the contour tilt vanish as the volume grows. Classify the joint paths on which Bessel ratios and normalized sector pairings converge, jointly with the sector cutoff, and determine the test-function regularity needed.

#### 1AE. Susceptibility and the Globally Minimized Three-Flavour Energy ([`T001-132`](../tasks/T001-132.yaml)) *(gap from `T001-110` / `T001-126`; completed)*
- **Claims:** `Ai:2020ptm#EQ-29`, `#EQ-30`, `#CLAIM-04`
- **Proposed open-outcome formalization:** Compare the susceptibility with the curvature of the global minimum energy, including vanishing coefficients. Determine where the small-angle branch exists, where it is a global minimizer, and whether its strong-coupling limit is uniform in the angle. The matching to QCD stays in Tier 3D.

#### 1AF. Two-Flavour Vacuum Formula Near and Away from $\pi$ ([`T001-134`](../tasks/T001-134.yaml)) *(gap from `T001-116` / `T001-128`; completed)*
- **Claims:** `Ai:2025quf#EQ-06`, `#LIMIT-01`
- **Proposed open-outcome formalization:** Determine the limiting error as the masses become equal along $s=\pi-k(b-a)$, where `T001-128` has a one-sided bound. Classify the parameters with negative residual cosine at general $s$.

#### 1AG. Window and Interior-Scale Conditions for the Truncated Quotient ([`T001-135`](../tasks/T001-135.yaml)) *(gap from `T001-119` / `T001-129`; completed)*
- **Claims:** `Ai:2020ptm#EQ-17`, `#LIMIT-04`
- **Proposed open-outcome formalization:** Determine which hypotheses on the interior scale and the window are necessary for the truncated fixed-sector ratio to approach the exact one, with and without the exterior index.

### Newly Seeded Tier 1 Formalization Gaps (Wave 14 — `T001-138`, `T001-140`, `T001-142`–`T001-143`)

These come from the audit of Wave 13 on 2026-12-24.

#### 1AH. Test-Function Subclasses, Windows, and Punctured Bessel Ratios Along Variable Tilts ([`T001-138`](../tasks/T001-138.yaml)) *(gap from `T001-102` / `T001-130`; completed)*
- **Claims:** `Ai:2020ptm#EQ-07`, `#ASSUMP-04`, `#LIMIT-02`
- **Proposed open-outcome formalization:** Extend `T001-130` to $|n|=|m|$ and punctured denominators, test individual test-function subclasses (including $\pi$-periodic and non-periodic windows), compare left-half-plane tilts, and test the fixed-cutoff correlator ratio of `T001-102` along variable tilts.

#### 1AI. Global Uniqueness, Full-Circle Differentiability, and Linearization Error in the Three-Flavour Potential ([`T001-140`](../tasks/T001-140.yaml)) *(gap from `T001-126` / `T001-132`; completed)*
- **Claims:** `Ai:2020ptm#EQ-29`, `#EQ-30`, `#CLAIM-04`
- **Proposed open-outcome formalization:** Classify global differentiability over all $q\in\mathbb{R}$, extend global minimizer uniqueness and strong-coupling convergence beyond $|q|<\pi/8$, bound the cubic linearization error at `CPlimits.tex` L1677, and express the $q=\pi$ boundary in physical quark-mass variables.

#### 1AJ. Two-Dimensional Boundary Layer Around Equal Masses and Angle $\pi$ ([`T001-142`](../tasks/T001-142.yaml)) *(gap from `T001-17` / `T001-134`; completed)*
- **Claims:** `Ai:2025quf#EQ-06`, `#LIMIT-01`
- **Proposed open-outcome formalization:** Prove global attainment in Extensions, extend fixed-slope limits to general real $k$, $b<a$, and oscillatory $c(b-a)$, classify unconstrained 2D approaches $(b_n\to a, s_n\to\pi, c_n\to\infty)$, and test the anomaly curvature and Hessian eigenvalues across the residual-cosine threshold.

#### 1AK. Unequal Cutoffs and Nonzero Charge Density in the Truncated Fixed-Sector Quotient ([`T001-143`](../tasks/T001-143.yaml)) *(gap from `T001-119` / `T001-135`; completed)*
- **Claims:** `Ai:2020ptm#EQ-17`, `#LIMIT-04`
- **Proposed open-outcome formalization:** Allow separate numerator and denominator cutoffs $M_1, M_2$ (`CPlimits.tex` L2055–2065), test retained vs flattened truncated quotients at nonzero charge density $d/(a+b)\to\gamma\in(0,\infty]$, derive an explicit non-asymptotic bound without $(|d|+M)^2/b<1$, and classify single nonzero shifts.

### Newly Seeded Tier 1 Formalization Gaps (Wave 15 — `T001-146`–`T001-151`)

These come from the `REPORT.md` `Partially Proved` audit on 2026-12-25 (covering all stale statuses/links and untracked formalizable Tier 1 gaps).

#### 1AL. Cure Stale Statuses, Notes, and Missing Lean Links Across Topic 001 ([`T001-146`](../tasks/T001-146.yaml) / [`F001-146`](../tasks/F001-146.yaml)) *(bookkeeping; completed via `F001-146`, certified by `R-F001-146`)*
- **Claims:** `Ai:2020ptm#EQ-06`, `#EQ-16`, `#EQ-29`, `#EQ-30`, `#EQ-31`, `#EQ-35`, `#CLAIM-04`, `Ai:2024cnp#EQ-07`, `#EQ-15`, `Ai:2025quf#EQ-09`, `#CLAIM-01`
- **Proposed work:** Bookkeeping only (`track: literature`). Reassess `formalization_status` on `Ai:2020ptm#EQ-35`, `#EQ-30`, `#EQ-31`; link existing theorems and refresh stale notes on `Ai:2024cnp#EQ-15` (`T001-42/55/60/70`), `Ai:2025quf#EQ-09` (`T001-25`), `Ai:2024cnp#EQ-07` (`T001-102`), `Ai:2020ptm#EQ-06` (`T001_102.hasSum_sectorZ`), `Ai:2020ptm#EQ-16` (`T001_71.bessel_order_two`), and `Ai:2025quf#CLAIM-01` (`T001-47/116/134/142`); and remove/reconcile the stale `rfl` link `T001_126.guarded_eq`.

#### 1AM. Higher-Order Hankel Asymptotics and Finite-$(x, M)$ Tail-Bound Boundary ([`T001-147`](../tasks/T001-147.yaml)) *(gap from `T001-71` / `T001-93` / `T001-98`; completed, certified by `R001-147` on `origin/main`)*
- **Claims:** `Ai:2020ptm#EQ-16`, `#LIMIT-04`
- **Proposed open-outcome formalization:** Extend `T001_71.bessel_order_two` to the general order-$K$ Hankel asymptotic expansion of $I_n(x)/I_0(x)$ with $O(x^{-(K+1)})$ remainder, and classify the intermediate finite-$(x,M)$ crossing between `besselTail x M` and `printedBound x M` left open by `T001-98`.

#### 1AN. Multi-Flavour Fixed-Sector Partition Function and Sum-First Finite-Volume Instanton Density ([`T001-148`](../tasks/T001-148.yaml)) *(gap from `T001-92` / `T001-100` / `T001-102`; completed, certified by `R001-148` on `origin/main`)*
- **Claims:** `Ai:2020ptm#EQ-06`, `#EQ-19`
- **Proposed open-outcome formalization:** Formalize the arbitrary-$N_f$ complex-argument fixed-sector partition function $Z_{\Delta n}$ and its $N_f \bmod 2$ phase shifts (`CPlimits.tex` L1385–1393), and evaluate the sum-first finite-volume instanton density and fluctuation (`CPlimits.tex` L2185–2187) against fixed-sector and volume-first cutoff limits.

#### 1AO. Direct Derivation of the Sector-Weight Differential Recurrence and Taylor Series ([`T001-149`](../tasks/T001-149.yaml)) *(gap from `T001-55` / `T001-60` / `T001-97`; completed, certified by `R001-149`)*
- **Claims:** `Ai:2020ptm#EQ-10`, `#EQ-11`, `#ASSUMP-05`, `#ASSUMP-06`, `#ASSUMP-07`
- **Proposed open-outcome formalization:** Derive $g'_d(\Omega)=f_1(0)(g_{d+1}+g_{d-1})$ directly from `SubvolumeConvolution`, `SmallVolumeAnsatz`, and `SlopeDominated` (and its `WeakAnsatz`/complex variants) without passing through the explicit Bessel solution, and connect to `T001_97.lattice_taylor_hasSum_besselISer`.

#### 1AP. Finite-Anomaly-Coupling Charged-Pion Scalar Coupling and $\varphi_1 + \varphi_2 = \xi$ Error ([`T001-150`](../tasks/T001-150.yaml)) *(gap from `T001-35` / `T001-45` / `T001-116` / `T001-134` / `T001-142`; completed, certified by `R001-150`)*
- **Claims:** `Ai:2025quf#CLAIM-01`, `#EQ-06`, `#LIMIT-01`
- **Proposed open-outcome formalization:** Drop exact `(C1)` ($\varphi_1+\varphi_2=\xi$) in `T001-35`/`T001-45`, evaluate `Re K` at exact finite-$|\lambda|$ two-flavour global minima (`T001-116`/`134`/`142`), determine the exact vanishing locus including near $m_1=m_2, \bar\theta+\xi=\pi$, bound the `(C1)` error as $c\to\infty$, and compare $U=u_0 e^{iP} u_0$ vs $U=U_0 e^{iP}$.

#### 1AQ. Full $N_f$-Flavour Large-$N_c$ Auxiliary-Field and Mass Lagrangian ([`T001-151`](../tasks/T001-151.yaml)) *(gap from `T001-25` / `T001-34` / `T001-96` / `T001-110`; completed, certified by `R001-151`)*
- **Claims:** `Ai:2025quf#EQ-12`, `#EQ-09`, `#EQ-10`, `#ASSUMP-03`
- **Proposed open-outcome formalization:** Combine the $N_f$-flavour quark-mass potential with `T001-25`'s auxiliary-field sector (`clearingcomment.tex` L222–249), compare the eliminated quadratic potential against the periodic cosine determinant potential (stationarity, $\eta'$ mass, susceptibility, $2\pi$-periodicity/cusps), and test $U(1)_A$ covariance under $\xi=\theta$ and $\xi=-\bar\alpha$.

### Newly Seeded Tier 1 Formalization Gaps (Wave 16 — `T001-153`–`T001-158`)

These come from the Wave 15 audit on 2026-12-26 ([`reports/formalization-audit-T001-146-152.md`](../reports/formalization-audit-T001-146-152.md)).

#### 1AR. Fixed-Ratio Tail Crossings, Explicit $M_0(x)$ Bounds & Uniform-in-$n$ Hankel Terms ([`T001-154`](../tasks/T001-154.yaml)) *(gap from `T001-147`; completed, certified by `R001-154`)*
- **Claims:** `Ai:2020ptm#EQ-16`, `#LIMIT-04`
- **Proposed open-outcome formalization:** Along fixed ratio $M/x = A > e$ as $x$ varies, classify existence and uniqueness of the crossing between `besselTail x M` and `printedBound x M`; derive explicit lower/upper bounds and large-$x$ / near-$x_{\mathrm{crit}}$ asymptotics for $M_0(x)$ in `printedBound_threshold`; test whether equality $T = R$ can occur for $M < M_0$; and compute general-$k$ leading terms / growing-$n$ breakdown of `rPoly k`.

#### 1AS. Explicit $q \neq 0$ Guards, Anti-Instanton/Charge Variances & Variable-Tilt Multi-Flavour Densities ([`T001-155`](../tasks/T001-155.yaml)) *(gap from `T001-148`; completed, certified by `R001-155`)*
- **Claims:** `Ai:2020ptm#EQ-06`, `#EQ-19`
- **Proposed open-outcome formalization:** Add explicit `q ≠ 0` wrappers for the imaginary-axis lemmas (`axis_shiftSum_error`, `axis_cutoff_no_limit`, etc.) to separate them from Lean's `0^0=1, 0^d=0` convention; compute sum-first variances for $\bar n$, $\Delta n = n - \bar n$, and $(n, \bar n)$ covariance; classify $\varepsilon = 0, \pi$ and variable tilts $w = ix e^{-i\varepsilon(x)}$; and link the `L2182` fixed-sector discrepancy note directly to `T001-100`.

#### 1AT. Formalize Automatic Slope Domination for Complex $\ell^1(\mathbb{Z})$ Convolution Semigroups ([`T001-156`](../tasks/T001-156.yaml)) *(gap from `T001-149` / `R001-149`; completed, certified by `R001-156`)*
- **Claims:** `Ai:2020ptm#EQ-10`, `#EQ-11`, `#ASSUMP-05`, `#ASSUMP-06`, `#ASSUMP-07`
- **Proposed open-outcome formalization:** Formalize the informal proof in `T001_149.lean` L35–57 showing that complex $\ell^1(\mathbb{Z})$ slices satisfying `SubvolumeConvolution`, unit initial mass, and coordinate right derivatives $A \in \ell^1(\mathbb{Z})$ yield $G_t = \exp(tP)$ and satisfy a summable slope majorant of $\ell^1$ norm $\le e^{\|A\|_1}-1$ on $0 < h \le 1$; extend Taylor reconstruction to `WeakAnsatz` and the signed complex ansatz; and test whether `BoundedSlopes` implies `SlopeDominated` under `SubvolumeConvolution`.

#### 1AU. Two-Dimensional Boundary Layer, Mirror Minima & $c \le \min(a,b)$ Regimes for Charged-Pion `Re K` ([`T001-157`](../tasks/T001-157.yaml)) *(gap from `T001-150` / `R001-150`; completed, certified by `R001-157`)*
- **Claims:** `Ai:2025quf#CLAIM-01`, `#EQ-06`, `#LIMIT-01`
- **Proposed open-outcome formalization:** Extend `T001_150.K_min_error` to the full 2D $(E_n, D_n)$ boundary layer of `T001-142` around $(m_1=m_2, s=\pi, c\to\infty)$; cover $s \in (-\pi, 0)$, the mirror minimum $(-\pi, 0)$ at $s=\pi$, and $c \le \min(a,b)$; and state the explicit $\cos((\varphi_1-\varphi_2)/4)\neq 0$ pole/blow-up condition in the $U = U_0 e^{iP}$ parametrization (`scalar_offDiag_right`).

#### 1AV. General-$N_f$ Cusp Thresholds, Full Hessian Spectrum & Minimized-Energy Comparison ([`T001-158`](../tasks/T001-158.yaml)) *(gap from `T001-151` / `R001-151`; completed via `F001-158`, certified by `R-F001-158`)*
- **Claims:** `Ai:2025quf#EQ-12`, `#EQ-09`, `#EQ-10`, `#ASSUMP-03`
- **Proposed open-outcome formalization:** Generalize `quadratic_at_pi` and `cosine_at_pi` from `Fin 3` to arbitrary $N_f \ge 1$ (`∃ i, A_i ≤ 2χ` and `C ≤ 2χ ∨ ∃ i, A_i ≤ 2χ`), compute closed-form kink sizes at cusps, prove full Hessian positive-definiteness / eigenvalue bounds for unequal $A_i$ (plus `D > 0` global minimality of `stationary_q`), sharpen `error_bound` from `5/96` to `1/24`, and bound $|E_{\cos}(t)+C-E_{\mathrm{quad}}(t)|$ and minimizer shift $|x_{\cos}(t)-x_{\mathrm{quad}}(t)|$.

#### 1AW. Reassess the 16 `extracted` Claims Carrying `lean_refs` ([`T001-153`](../tasks/T001-153.yaml)) *(bookkeeping; completed via `F001-153`, certified by `R-F001-153`)*
- **Claims:** `Ai:2020ptm#ASSUMP-02`, `#ASSUMP-04`, `#LIMIT-03`, `#LIMIT-04`, `#LIMIT-06`, `#LIMIT-08`, `#CLAIM-04`, `Ai:2024cnp#LIMIT-05`, `#ASSUMP-09`, `#LIMIT-08`, `#DEF-02`, `#DEF-03`, `#CLAIM-06`, `Ai:2024vfa#LIMIT-04`, `#EQ-11`, `#CLAIM-02`
- **Proposed work:** Bookkeeping only (`track: literature`, no Lean changes). Reassess `formalization_status` for the 16 `extracted` items that already carry 2–47 `lean_refs` each.

---

## Tier 2 — Completed / Submitted (`T001-56`–`T001-59`, `T001-65`–`T001-68`, `T001-75`–`T001-78`, `T001-82`–`T001-83`) & Open / Newly Seeded (`T001-84`–`T001-85`, `T001-88`–`T001-89`, `T001-105`–`T001-106`, `T001-109`, `T001-111`–`T001-113`, `T001-120`, `T001-131`, `T001-133`, `T001-136`–`T001-137`, `T001-139`, `T001-141`, `T001-144`–`T001-145`, `T001-152`)

Formalizable with explicit finite-dimensional, separable-Hilbert, or discrete-lattice toy models:

### Completed & Submitted Tier 2 Tasks

#### 2A. Subvolume Exterior Removal & Local Phase Assignment ([`T001-56`](../tasks/T001-56.yaml) / [`F001-56`](../tasks/F001-56.yaml)) — *completed via `F001-56`; certified by `R-F001-56`*
- **Claims (`partially_proved`):** `Ai:2024cnp#EQ-08`, `Ai:2024cnp#EQ-09`, `Ai:2024cnp#EQ-12`, `Ai:2024cnp#EQ-13`, `Ai:2025quf#EQ-11`
- **Scope:** Unified the exterior-volume limit ($\Omega_2 \to \infty$) cancellation of $I_{\Delta n - \Delta n_1}(2\kappa\Omega_2)(-1)^{N_f(\Delta n - \Delta n_1)} e^{i\alpha(\Delta n - \Delta n_1)}$ with `T001-28` (`ChargeCutoff`), establishing conditional ratio limits, first-moment shifts on cancelling windows, and single-pair $(\delta_1, \delta_0)$ odd-root nonexistence. Followed up by `T001-61`, `T001-62`, and `T001-71`.

#### 2B. Local vs Global Topological Susceptibility Under Reversed Limit Orders ([`T001-57`](../tasks/T001-57.yaml)) — *completed; certified by `R001-57`*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `Ai:2024cnp#DEF-03`, `Ai:2024cnp#CLAIM-03`
- **Scope:** Quantum-rotor model comparing fixed-window $\chi_{\mathrm{loc}}$ against $\chi_{\mathrm{glob}}$ under both limit orders, including exceptional-locus asymptotics and window-length dependence. Followed up by `T001-63`, `T001-68`, `T001-72`, `T001-78`, `T001-79`, `1N`, and `2P`.

#### 2C. Spectral Expansion & Large-Euclidean-Time Vacuum Projection ([`T001-58`](../tasks/T001-58.yaml)) — *completed; certified by `R001-58`*
- **Claims (`extracted` / `partially_proved`):** `Ai:2022htq#EQ-04`, `Ai:2022htq#EQ-05`, `Ai:2022htq#EQ-06`
- **Scope:** Countable-spectrum dominated-convergence vacuum projection, uniform-gap exponential bound, degeneracy/vanishing-gap/non-summability/threshold counterexamples, and finite-dimensional unitary boundary-summed vs fixed-boundary contrast. Followed up by `T001-65`, `T001-75`, `T001-82`, and `2Q`.

#### 2D. Hermiticity & Common Gauge Phase on the Configuration Slice ([`T001-59`](../tasks/T001-59.yaml)) — *completed; certified by `R001-59`*
- **Claims (`extracted`):** `Ai:2024vfa#EQ-11`, `Ai:2024vfa#CLAIM-02`, `Ai:2024cnp#CLAIM-06`, `Ai:2024cnp#CLAIM-07`
- **Scope:** Discrete inner-product-space analysis showing cross-sector vanishing without self-adjointness, a $\mathbb{C}^2$ counterexample where Hermiticity and $[H, U] = 0$ do not force a common Bloch angle, a connected-Hamiltonian-graph sufficient condition, and a degenerate-energy superposition witness. Followed up by `T001-66`, `T001-67`, `T001-76`, `T001-77`, `T001-83`, `2O`, and `2R`.

#### 2E. Separable Hilbert-Space Spectral Resolution & Continuous-Spectrum Vacuum Projection ([`T001-65`](../tasks/T001-65.yaml)) — *completed; certified by `R001-65`*
- **Claims (`partially_proved`):** `Ai:2022htq#EQ-04`, `#EQ-05`, `#EQ-06`, `Ai:2022htq#ASSUMP-03`, `#ASSUMP-05`
- **Scope:** Separable `HilbertBasis ℕ ℂ H` iterated projection without trace-class, exact unconditional 3-index summability criterion, unbounded-below failure counterexamples, and finite-Borel-measure threshold mass extraction $e^{aT}\int_{[a,\infty)} e^{-ET}\,d\mu(E) \to \mu(\{a\})$. Followed up by `T001-75`.

#### 2F. 1D Bloch-Domain Symmetry & Boundary-Term Coupling Across $\theta$-Sectors ([`T001-66`](../tasks/T001-66.yaml)) — *completed; certified by `R001-66`*
- **Claims (`extracted`):** `Ai:2024vfa#CLAIM-02`, `Ai:2024vfa#EQ-11`, `Ai:2024cnp#CLAIM-06`
- **Scope:** Integration-by-parts boundary form for $-d^2/dx^2$ on $C^2([0, L])$ Bloch domains (mutual symmetry iff $\theta_1 = \theta_2$; restricted zero-trace coexistence) and cyclic $\mathbb{Z}/M\mathbb{Z}$ orthogonality. Followed up by `T001-76`.

#### 2G. Discrete Winding-Shift + Parity Algebra & Energy-Eigenstate Parity ([`T001-67`](../tasks/T001-67.yaml)) — *completed; certified by `R001-67`*
- **Claims (`partially_proved`):** `Ai:2024cnp#CLAIM-07`
- **Scope:** Discrete $(H, U, P)$ model with $P U P = U^{-1}$ and $[H, U] = 0$: exclusion of ordinary parity outside $\pi\mathbb{Z}$, orthogonal degenerate partners at $-\theta$, exact simple-eigenline criterion at $\theta \in \pi\mathbb{Z}$, and transported parity $P_\theta$ vs ordinary parity. Followed up by `T001-77`.

#### 2H. Gapped Finite-Correlation-Length Toy Model for Local vs Global Susceptibility ([`T001-68`](../tasks/T001-68.yaml)) — *completed; certified by `R001-68`*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03`
- **Scope:** Prescribed open-interval exponential correlator $A e^{-D|\tau-\tau'|}$ with `T001-57` winding weights at $s = 0$: $\chi_{\mathrm{loc}} \to B = 2A/D$, $\chi_{\mathrm{glob}} \to B - c$ (volume-first on regular cutoffs; vanishes iff $B = c$) vs $B$ (sectors-first off half-integers), and odd-root / half-integer nonexistence/divergence. Followed up by `T001-78`.

#### 2I. Operator-Insertion Ratios & Continuous-Spectrum Threshold Ratios ([`T001-75`](../tasks/T001-75.yaml)) — *completed; certified by `R001-75`*
- **Claims (`partially_proved`):** `Ai:2022htq#EQ-04`, `#EQ-05`, `#EQ-06`, `Ai:2022htq#ASSUMP-03`
- **Scope:** Separable `HilbertBasis` bounded-operator insertion ratios (rank-one ground projection vs degenerate ground spaces and vanishing boundary overlaps) and continuous-spectrum threshold ratios (`AtEdge`, `weighted_threshold_ac`, `threshold_ratio`). Followed up by `T001-82`.

#### 2J. Unitary $U(2)$ Boundary Conditions & Circle Wave-Packet Orthogonality ([`T001-76`](../tasks/T001-76.yaml)) — *completed; certified by `R001-76`*
- **Claims (`extracted`):** `Ai:2024vfa#CLAIM-02`, `Ai:2024vfa#EQ-11`, `Ai:2024cnp#CLAIM-06`
- **Scope:** Green-adjoint classification of maximal boundary conditions for $-d^2/dx^2$ on $[0, L]$, single-valued self-adjoint Hilbert graph construction without Sobolev trace identification, $L^2([0, L])$ Bloch eigenbasis completeness, and circle Parseval smeared orthogonality. Followed up by `T001-83`.

#### 2K. Tight-Binding Winding Lattice: Parity, Sector Energies & Two Angles ([`T001-77`](../tasks/T001-77.yaml) / [`F001-77`](../tasks/F001-77.yaml)) — *fix `F001-77` merged (`R-F001-77` open)*
- **Claims (`partially_proved` / `extracted`):** `Ai:2024cnp#CLAIM-07`, `Ai:2024vfa#CLAIM-02`
- **Scope:** Concrete nearest-neighbour Peierls-phase hopping model `hopL` and twisted translation `transL` on $\mathbb{Z} \to \mathbb{C}$ and finite rings $\mathbb{Z}/M\mathbb{Z}$, proving constrained dispersion $E = \varepsilon - 2t\cos(\gamma - a)$, definite parity iff $\gamma - a \in \pi\mathbb{Z}$, and independent commuting-operator angle locking vs decoupling. Remaining gaps moved to `2O`.

#### 2L. Periodic Winding Model with Exact Charge Constraint ([`T001-78`](../tasks/T001-78.yaml) / [`F001-78`](../tasks/F001-78.yaml)) — *completed via `F001-78`; certified by `R-F001-78`*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03`
- **Scope:** Circular lattice of $L$ sites with uniform single-step compensated charge configurations obeying $\sum_{t,t'} F_k(t, t') = k^2$ within each sector, demonstrating that without a local transfer matrix the local amplitude $B$ can still vary independently of $m$. Remaining gaps moved to `2P`.

#### 2M. Multi-Time Two-Point Correlator Projection & Unbounded Polynomial-Growth Observables ([`T001-82`](../tasks/T001-82.yaml)) — *merged (`R001-82` open)*
- **Claims (`partially_proved`):** `Ai:2022htq#EQ-04`, `#EQ-05`, `#EQ-06`, `Ai:2022htq#ASSUMP-03`
- **Scope:** Two-point correlator large-$T$ projection (`twoPoint_compressed_limit`, `twoPoint_vacuum_limit`), degeneracy & zero-overlap pathologies, band-limited polynomial-growth damped operators, and super-exponential failure for $c_n = e^{n^2}$. Remaining gaps moved to `2Q`.

#### 2N. Sobolev $H^2([0, L])$ Domain Identification & Periodic-Operator Bloch–Floquet Decomposition ([`T001-83`](../tasks/T001-83.yaml)) — *merged (`R001-83` open)*
- **Claims (`extracted`):** `Ai:2024vfa#CLAIM-02`, `Ai:2024vfa#EQ-11`, `Ai:2024cnp#CLAIM-06`
- **Scope:** Weighted Fourier `InH2Bloch` domain equivalence to `T001-76`'s Hilbert graph with uniform $C^1$ convergence and exact Bloch traces, plus 1-band and $N$-band unitary Bloch–Floquet diagonalization of periodic lattice Hamiltonians and direct-integral orthogonality over $S^1$. Remaining gaps moved to `2R`.

### Open Wave 8 & Newly Seeded Wave 9 Tier 2 Formalization Gaps (`T001-84`–`T001-85`, `T001-88`–`T001-89`)

#### 2O. Parameter-Dependent Level Crossing at $\theta = \pi$ & $\ell^2(\mathbb{Z})$ Spectral Analysis for Rotor / Tight-Binding Models ([`T001-84`](../tasks/T001-84.yaml)) *(gap from `T001-77` / `R001-77` / `F001-77`; open)*
- **Claims (`partially_proved` / `extracted`):** `Ai:2024cnp#CLAIM-07`, `Ai:2024vfa#CLAIM-02`
- **Proposed open-outcome formalization:** Close the two gaps flagged in `R001-77` and `T001-77`: (i) construct a concrete parity-symmetric rotor or 2-band periodic-lattice Hamiltonian $H(\theta, V)$ exhibiting an exact parameter-dependent ground-state level crossing at $\theta = \pi$ as the potential/coupling $V$ varies (testing spontaneous parity breaking at $\theta = \pi$ for $V = 0$ vs gap opening and definite-parity ground state for $V \neq 0$); and (ii) formalize the nearest-neighbour hopping operator `hopL` as a genuine bounded self-adjoint operator on $\ell^2(\mathbb{Z})$ (not just algebraic functions $\mathbb{Z} \to \mathbb{C}$), determining its spectrum $[\varepsilon - 2|t|, \varepsilon + 2|t|]$ and proving absence of normalizable $\ell^2(\mathbb{Z})$ plane-wave eigenvectors.

#### 2P. Genuine Local Positive Transfer-Matrix Model with Exact Winding Sum Rule & Reflection Positivity ([`T001-85`](../tasks/T001-85.yaml)) *(gap from `T001-78` / `R001-78` / `F001-78`; open)*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03`
- **Proposed open-outcome formalization:** Close the locality gap noted in `T001-78` (which used a non-local global-compensation mixture rather than a local transfer matrix): construct a genuine **local** discrete-time positive transfer-matrix / i.i.d. local-step winding model on a circular lattice of $L$ sites (e.g. local winding increments $q_t \in \{-1, 0, +1\}$ or Villain-type local steps with factorized positive Boltzmann weight $\prod_{t=1}^L w(q_t)$ conditioned on $\sum_{t=1}^L q_t = k$), verify reflection positivity and the exact finite-volume charge sum rule $\sum_{t,t'} F_k(t, t') = k^2$, and evaluate $\chi_{\mathrm{loc}}$ vs $\chi_{\mathrm{glob}}$ under both limit orders to determine whether locality + positivity + sum rule forces $B = c$ (making $\chi_{\mathrm{glob}} \to 0$ in the volume-first order).

#### 2Q. General Non-Band-Limited Unbounded Observables & Two-Point Unbounded Correlator Projection Under Gibbs Summability ([`T001-88`](../tasks/T001-88.yaml)) *(gap from `T001-82`)*
- **Claims (`partially_proved`):** `Ai:2022htq#EQ-04`, `#EQ-05`, `#EQ-06`, `Ai:2022htq#ASSUMP-03`
- **Proposed open-outcome formalization:** Extend `T001-82`'s band-limited single-time polynomial-growth result to (i) general non-band-limited observables $\mathcal{O}$ with arbitrary off-diagonal matrix elements obeying $\|a_{mn}\| \le C(1 + |E_m|^p)(1 + |E_n|^p)$ under a Gibbs-summability / trace-class hypothesis $\sum_n e^{-(E_n - E_0) T_0} < \infty$ (proving Hilbert–Schmidt / bounded damping of $e^{-HT/2}\mathcal{O}e^{-HT/2}$ for $T > T_0$ and ratio convergence), and (ii) two-point Euclidean correlators of unbounded polynomial-growth observables $\mathcal{O}_1, \mathcal{O}_2$ at fixed $\tau > 0$ (determining the exact $\tau$-range and summability conditions for large-$T$ vacuum projection).

#### 2R. Continuous 1D Periodic-Potential Bloch–Floquet Decomposition on $L^2(\mathbb{R})$ & $H^2([0, L])$ Traces for General $U(2)$ Extensions ([`T001-89`](../tasks/T001-89.yaml)) *(gap from `T001-83`)*
- **Claims (`extracted`):** `Ai:2024vfa#CLAIM-02`, `Ai:2024vfa#EQ-11`, `Ai:2024cnp#CLAIM-06`
- **Proposed open-outcome formalization:** Extend `T001-83` from discrete lattice Hamiltonians and pure Bloch domains to (i) the continuous 1D periodic Schrödinger operator $H = -d^2/dx^2 + V(x)$ on $L^2(\mathbb{R})$ (with $L$-periodic bounded continuous $V$), formalizing the unitary Zak / Bloch–Floquet transform $L^2(\mathbb{R}) \to L^2(S^1; L^2([0, L]))$ and proving fiberwise intertwining with $H_\theta = -d^2/dx^2 + V(x)$ on the `InH2Bloch` domain of `T001-83`; and (ii) characterizing the $H^2([0, L])$ boundary-trace domains of general non-Bloch $U(2)$ self-adjoint extensions (Dirichlet, Neumann, Robin, and mixed) from `T001-76`.

### Newly Seeded Tier 2 Formalization Gaps (Wave 10 — `T001-105`–`T001-106`)

#### 2S. Finitely Many Sectors: Double Well and Ring of Minima ([`T001-105`](../tasks/T001-105.yaml)) *(gap from `T001-28`)*
- **Claims (`extracted`):** `Ai:2020ptm#EQ-32`, `#CLAIM-06`
- **Proposed open-outcome formalization:** Compute the sector sums and parity ratio of a two-state tunnelling model, determine when the large-time limit commutes with a finite sector sum, and compare with a ring of $M$ minima as $M \to \infty$. The gauge-theory superselection statement stays in Tier 3D.

#### 2T. Rotated Time Contour in Finite Mode Models ([`T001-106`](../tasks/T001-106.yaml)) *(gap from `T001-95` / `T001-97`)*
- **Claims (`extracted`):** `Ai:2020ptm#DEF-05`, `#EQ-21`, `#EQ-26`, `#EQ-27`, `#ASSUMP-10`
- **Proposed open-outcome formalization:** Check the rotated Clifford algebra and operator map, determine where the $\vartheta$-adjoint pairing of explicit Gaussian modes converges and is independent of the contour, and test the propagator prefactor on finite spans.

### Newly Seeded Tier 2 Formalization Gaps (Wave 11 — `T001-109`, `T001-111`–`T001-113`, `T001-120`)

These come from the registry audit of 2026-12-22. Each replaces a deferred continuum statement by a finite or one-dimensional model. The continuum statements stay in Tier 3.

#### 2U. Determinant Phase in Finite Chiral Block Models ([`T001-109`](../tasks/T001-109.yaml)) *(gap from `T001-95`)*
- **Claims:** `Ai:2020ptm#EQ-24`, `#EQ-28`, `#ASSUMP-06`, `#DEF-02`
- **Proposed open-outcome formalization:** For an anti-Hermitian off-diagonal block matrix with block sizes $a$ and $b$ plus a chiral mass term, compute the determinant as a function of the mass phase, including several flavours and vanishing mass. Compare with the printed determinant phase. The continuum index theorem and regularization stay in Tier 3D.

#### 2V. Instanton-Gas Sums from Integration over Independent Centres ([`T001-111`](../tasks/T001-111.yaml)) *(gap from `T001-102`)*
- **Claims:** `Ai:2020ptm#ASSUMP-02`, `#EQ-02`, `#EQ-03`
- **Proposed open-outcome formalization:** Integrate one-body insertions over independent centres and collective coordinates in a finite measure space, and compare with the double sums that `T001-102` takes as input. Determine when the overlap can be replaced by its average. Interactions between instantons and the determinants stay in Tier 3.

#### 2W. Subvolume Susceptibility with Boundary-Straddling Charges ([`T001-112`](../tasks/T001-112.yaml)) *(gap from `T001-103`)*
- **Claims:** `Ai:2020ptm#LIMIT-03`, `#EQ-18`, `Ai:2024cnp#LIMIT-05`
- **Proposed open-outcome formalization:** Give each member of a Poisson gas an extended charge profile and compute the variance of the charge inside a finite window. Determine the correction to the point-charge result and its dependence on window and profile size.

#### 2X. Gauge Projector and Temporal Links for a Finite Gauge Group ([`T001-113`](../tasks/T001-113.yaml)) *(gap from `T001-51`)*
- **Claims:** `Ai:2024cnp#EQ-18`, `#EQ-19`, `#ASSUMP-09`, `#LIMIT-08`
- **Proposed open-outcome formalization:** On a finite spatial graph with a finite gauge group, average over all gauge transformations or over those trivial on a boundary. Compare the resulting projectors, traces and temporal-link sums. The continuum path integral stays in Tier 3B.

#### 2Y. Mode-Sum Origin of the Rotor Contact Term ([`T001-120`](../tasks/T001-120.yaml)) *(gap from `T001-32`)*
- **Claims:** `Ai:2025quf#EQ-01`, `#EQ-02`
- **Proposed open-outcome formalization:** Truncate the Gaussian fluctuation modes of the periodic rotor and determine the limit of the density correlator against test functions. Compare with the contact and constant terms assumed in `T001-11` and `T001-32`.

### Newly Seeded Tier 2 Formalization Gaps (Wave 13 — `T001-131`, `T001-133`, `T001-136`–`T001-137`)

These come from the audit of Wave 12 on 2026-12-24.

#### 2Z. Joint Cutoff and Period Limits of the Rotor Correlator ([`T001-131`](../tasks/T001-131.yaml)) *(gap from `T001-120` / `T001-122`; completed)*
- **Claims:** `Ai:2025quf#EQ-01`, `#EQ-02`
- **Proposed open-outcome formalization:** Determine the windowed correlator when the mode cutoff and $\beta$ grow together. Treat windows and non-periodic test functions for fixed endpoints, including insertions at a boundary.

#### 2AA. Instanton Counts and Mass Derivatives ([`T001-133`](../tasks/T001-133.yaml)) *(gap from `T001-111` / `T001-115` / `T001-126`; completed)*
- **Claims:** `Ai:2020ptm#EQ-02`, `#EQ-12`, `#EQ-13`, `#ASSUMP-02`
- **Proposed open-outcome formalization:** Compare the integrated count-model correlator with the Wirtinger derivatives of the partition function in each sector. Determine what supplies the one-body moments that `T001_126.count_bessel` assumes, and test a volume-dependent overlap. Interactions and determinants stay in Tier 3.

#### 2AB. Projectors at Large Powers and on General Finite Graphs ([`T001-136`](../tasks/T001-136.yaml)) *(gap from `T001-113` / `T001-123`; completed)*
- **Claims:** `Ai:2024cnp#EQ-18`, `#EQ-19`, `#ASSUMP-09`, `#LIMIT-08`
- **Proposed open-outcome formalization:** Determine the large-power limit of projected trace ratios and the graphs, boundary sets and finite groups for which the full and boundary-restricted projectors agree. The continuum path integral stays in Tier 3B.

#### 2AC. Existence of the Captured-Charge Law ([`T001-137`](../tasks/T001-137.yaml)) *(gap from `T001-112` / `T001-128`; completed)*
- **Claims:** `Ai:2024cnp#LIMIT-05`, `Ai:2020ptm#LIMIT-03`
- **Proposed open-outcome formalization:** Determine when a probability law with the stated characteristic function exists, with its moments and integrality. Classify box profiles that wrap around the circle.

### Newly Seeded Tier 2 Formalization Gaps (Wave 14 — `T001-139`, `T001-141`, `T001-144`–`T001-145`)

These come from the audit of Wave 13 on 2026-12-24.

#### 2AD. Fixed-Endpoint Joint Limits, Wrapping Windows, and Thermal Winding Averages ([`T001-139`](../tasks/T001-139.yaml)) *(gap from `T001-16` / `T001-131`; completed)*
- **Claims:** `Ai:2025quf#EQ-01`, `#EQ-02`
- **Proposed open-outcome formalization:** Evaluate the joint $(N,\beta)$ limit for fixed-endpoint rotor modes (interior and boundary-layer windows), average the periodic window integral over thermal winding sectors, treat wrapping windows $L>\beta/2$, and relax `ContDiff` to `ContDiffOn` on $[0,\beta]$.

#### 2AE. Single-Bessel Collapse, Finite-Volume Partition Zeros, and Massless Limit ([`T001-141`](../tasks/T001-141.yaml)) *(gap from `T001-126` / `T001-133`; completed)*
- **Claims:** `Ai:2020ptm#EQ-02`, `#EQ-12`, `#EQ-13`, `#ASSUMP-02`
- **Proposed open-outcome formalization:** Characterize radial scale functions $\beta(|z|^2)$ for which Wirtinger derivatives produce single-order Bessel functions, locate finite-volume zeros of the truncated partition function at $\theta+\alpha=0$, test smoothness through $z=0$ and the $m\to 0^+$ limit, and instantiate `box_deficit` on $[-L,L]^d$.

#### 2AF. Unitary vs Wick-Rotated Trace Ratios and Spectral-Gap Rates on Finite Graphs ([`T001-144`](../tasks/T001-144.yaml)) *(gap from `T001-136`; completed)*
- **Claims:** `Ai:2024cnp#EQ-18`, `#EQ-19`, `#ASSUMP-09`, `#LIMIT-08`
- **Proposed open-outcome formalization:** Compare unitary $U=\exp(-iH\Delta t)$ and Wick-rotated trace ratios, separate genuine non-vanishing denominator convergence from totalized $a/0=0$, determine spectral-gap rates and simple top-modulus eigenvalue limits, and extend projector agreement to disconnected graphs.

#### 2AG. Intensive vs Extensive Integrality Limits and the Infinite-Line Captured-Charge Law ([`T001-145`](../tasks/T001-145.yaml)) *(gap from `T001-112` / `T001-137`; completed)*
- **Claims:** `Ai:2024cnp#LIMIT-05`, `Ai:2020ptm#LIMIT-03`
- **Proposed open-outcome formalization:** Compare $\phi(2\pi)$, $\mathbb{P}(Q\in\mathbb{Z})$, and $-l^{-d}\log\phi(t)$ for $d$-dimensional cube windows $[0,l]^d$ as $l\to\infty$ and under joint $(\kappa,w,l)$ scaling; construct the infinite-line law $\nu_\infty$ without `[IsFiniteMeasure μ]` and the periodized circle density $g_L$.

### Newly Seeded Tier 2 Formalization Gaps (Wave 15 — `T001-152`)

#### 2AH. General $N\times N$ Matrix Chern–Simons Transgression and Nonzero-Winding $SU(2)$ Maps ([`T001-152`](../tasks/T001-152.yaml)) *(gap from `T001-29`; completed, certified by `R001-152`)*
- **Claims:** `Ai:2024vfa#EQ-06`, `#CLAIM-01`
- **Proposed open-outcome formalization:** Generalize `T001-29`'s $2\times 2$ Abelian zero-winding Chern–Simons shift identity to arbitrary $N\times N$ complex matrices (or a cyclic-trace $\mathbb{C}$-algebra), construct explicit smooth non-Abelian degree-$k$ $SU(2)$ maps on $[0,1]^3$ with nonzero Maurer–Cartan winding integral equal to $k\in\mathbb{Z}$, and prove additivity of the winding integral under pointwise multiplication of periodic maps. Continuum $T^4$ principal-bundle geometry stays in Tier 3C.

### Newly Seeded Tier 2 Formalization Gaps (Wave 16 — `T001-159`)

#### 2AI. Boundary-Constant $SU(2)$ Maps, $SU(N)$ Embeddings, Nonzero Boundary Flux & General Integrality ([`T001-159`](../tasks/T001-159.yaml)) *(gap from `T001-152` / `R001-152`; completed, certified by `R001-159`)*
- **Claims:** `Ai:2024vfa#EQ-06`, `#CLAIM-01`
- **Proposed open-outcome formalization:** Construct explicit smooth maps $U_k : \mathbb{R}^3 \to SU(2)$ equal to $I$ on all of $\partial[0,1]^3$ (not merely periodic with $U_k(0,0,1/2)=-I$); embed $U_k$ into $SU(N)$ ($N \ge 3$) as $U_k \oplus I_{N-2}$ and prove `winding = k` and `csFunctional_shift = k` for periodic $N\times N$ potentials $A$; exhibit explicit nonzero boundary-flux witnesses for `winding_mul_boundary` / `csFunctional_gauge_boundary`; and establish $W[U] \in \mathbb{Z}$ for general smooth periodic $U : T^3 \to SU(2)$ (or prove homotopy invariance of $W[U]$).

---

<a id="wave-12"></a>

## Wave 12 — Completed Follow-Ups (`T001-121`–`T001-129`)

`T001-121` was promoted from `ANOM-001-18`. The other tasks close gaps found in the audit of 2026-12-23. All are certified, `T001-126` after its fix.

| Task | Claim IDs | Scope and what remains |
| :--- | :--- | :--- |
| [`T001-121`](../tasks/T001-121.yaml) | `Ai:2024vfa#ASSUMP-10`, `#LIMIT-04` | Phase characters of $SU(n)$, $U(n)$ and pointwise mapping groups, and additivity on configuration differences. Continuous gauge maps are not covered. *(certified by `R001-121`)* |
| [`T001-122`](../tasks/T001-122.yaml) | `Ai:2025quf#EQ-01`, `#EQ-02` | Fixed-endpoint and periodic rotor covariances, mixed derivatives, and cutoff limits over arbitrary windows for periodic modes. Remaining cases moved to `2Z`. *(certified by `R001-122`)* |
| [`T001-123`](../tasks/T001-123.yaml) | `Ai:2024cnp#EQ-18`, `#EQ-19`, `#ASSUMP-09`, `#LIMIT-08` | Closed-path covariance on finite graphs, one-edge and one-loop projectors, and the character part of the trace. General graphs and large powers moved to `2AB`. The higher-dimensional remainder is not split into irreducible representations. *(certified by `R001-123`)* |
| [`T001-124`](../tasks/T001-124.yaml) | `Ai:2024vfa#ASSUMP-10`, `#LIMIT-04` | Character classifications on finite and infinite domains, and the density criterion for discrete groups. The compact and locally compact converses assume `LCASeparation`. *(certified by `R001-124`)* |
| [`T001-125`](../tasks/T001-125.yaml) | `Ai:2020ptm#EQ-07`, `#EQ-27`, `#ASSUMP-10` | Finite non-orthogonal modes, imaginary-axis and left-half-plane behaviour, and failure of uniformity in the tilt. Volume-dependent tilt moved to `1AD`. *(certified by `R001-125`)* |
| [`T001-126`](../tasks/T001-126.yaml) / [`F001-126`](../tasks/F001-126.yaml) | `Ai:2020ptm#ASSUMP-02`, `#EQ-02`, `#EQ-03`, `#EQ-29`, `#CLAIM-04` | Inverse-free susceptibility, small-angle branch and double sum over instanton counts. Global minimum moved to `1AE`, one-body moments to `2AA`. *(completed via `F001-126`; certified by `R-F001-126`)* |
| [`T001-127`](../tasks/T001-127.yaml) | `Ai:2020ptm#EQ-12`, `#EQ-13`, `#EQ-24`, `#EQ-28` | Determinant modulus and phase for all mass signs, and both iterated limits of the left- and right-handed insertions. General joint cutoff-volume paths are not treated. *(certified by `R001-127`)* |
| [`T001-128`](../tasks/T001-128.yaml) | `Ai:2024cnp#LIMIT-05`, `Ai:2025quf#EQ-06`, `#LIMIT-01` | Charge capture on a circle and finite-coupling error near $\pi$. The probability law is assumed (`2AC`), the error bound near equal masses is one-sided and the odd branch is classified at $s=\pi$ (`1AF`). *(certified by `R001-128`)* |
| [`T001-129`](../tasks/T001-129.yaml) | `Ai:2024cnp#CLAIM-01`, `Ai:2020ptm#EQ-17`, `#LIMIT-04`, `#LIMIT-06` | Mean density for all real $\kappa$, finite-cutoff denominator zeros and growing-index quotients at fixed interior scale. Conditions with a varying interior scale moved to `1AG`. *(certified by `R001-129`)* |

### Audit candidates not seeded (2026-12-24)

- **Continuous gauge maps:** For compact $M$, determine the abstract phase characters of $C(M, SU(2))$, with and without a condition fixing the maps at a point or on a boundary (`Ai:2024vfa#ASSUMP-10`, gap from `T001-121` / `T001-124`).
- **Infinitely many rotated modes:** Determine whether the rotated Hermite-mode expansion converges on $L^2$ for contour angles between $\pi/4$ and $\pi/2$ (`Ai:2020ptm#EQ-27`, `#ASSUMP-10`, gap from `T001-125`).
- **Character separation:** Prove or replace `LCASeparation` for compact Abelian groups, which `T001_124.compact_iff` takes as a hypothesis. No ready-made theorem was found in the pinned Mathlib.
- **Joint paths for the condensate:** Extend the linear-ray and critical-window results of `T001-69`, `T001-74`, `T001-81` and `T001-87` to general complex mass and scale function, including cutoffs that grow more slowly than the volume (`Ai:2020ptm#EQ-13`, gap from `T001-127`).

### Maintenance (no task seeded)

- `T001_126.guarded_eq` holds by `rfl` since `F001-126` but is still linked in `Ai_2020ptm/claims.yaml`. `T001_110.susceptibility_eq_inverse` contains the comparison with the reciprocal form.
- The docstring of `T001_127.log_deriv_quarter_turn` mentions the full derivative quotient and its nonvanishing. The theorem states only the value of the second term.
- `T001_127.partition_cutoff` and `T001_115.fullZ_limit` have the same statement.

---

<a id="wave-13"></a>

## Wave 13 — Completed Follow-Ups (`T001-130`–`T001-137`)

All eight tasks from the Wave 12 audit are certified, `T001-133` after its fix `F001-133`. Detailed audit findings are recorded in [`reports/formalization-audit-T001-130-137.md`](../reports/formalization-audit-T001-130-137.md).

| Task | Claim IDs | Scope and what remains |
| :--- | :--- | :--- |
| [`T001-130`](../tasks/T001-130.yaml) | `Ai:2020ptm#EQ-07`, `#ASSUMP-04`, `#LIMIT-02` | Variable-tilt Bessel ratio parity split ($x\varepsilon\to\infty$ vs $x^2\varepsilon\to\infty$) and uniform $C^1$ sector pairings. Punctured denominators, test subclasses, non-periodic windows, and variable-tilt correlator ratios moved to `1AH`. *(certified by `R001-130`)* |
| [`T001-131`](../tasks/T001-131.yaml) | `Ai:2025quf#EQ-01`, `#EQ-02` | Joint $(N,\beta)$ periodic rotor windows, Gibbs crossings of `share`, and fixed-endpoint boundary weights. Fixed-endpoint joint limits, thermal winding averages, and wrapping windows moved to `2AD`. *(certified by `R001-131`)* |
| [`T001-132`](../tasks/T001-132.yaml) | `Ai:2020ptm#EQ-29`, `#EQ-30`, `#CLAIM-04` | Global minimum attainment, $E''(0)=\chi$ for $A_i,C\ge 0$, $q=\pi$ cusp criterion, and $O(1/C)$ strong-coupling rate on $|q|<\pi/8$. Global differentiability, uniqueness on $(-\pi,\pi)$, strong-coupling on $|q|\le\pi/2$, and cubic linearization moved to `1AI`. *(certified by `R001-132`)* |
| [`T001-133`](../tasks/T001-133.yaml) / [`F001-133`](../tasks/F001-133.yaml) | `Ai:2020ptm#EQ-02`, `#EQ-12`, `#EQ-13`, `#ASSUMP-02` | Independent-centre count series vs sector Wirtinger derivatives, open-box deficit, and volume-dependent $H(V)\to h$ (`F001-133` restored `ASSUMP-02` to `extracted`). Single-Bessel converse, $\theta+\alpha=0$ finite-volume zeros, and $z=0$ smoothness moved to `2AE`. *(completed via `F001-133`; certified by `R-F001-133`)* |
| [`T001-134`](../tasks/T001-134.yaml) | `Ai:2025quf#EQ-06`, `#LIMIT-01` | Fixed-slope limiting error along $s=\pi-k(b-a)$, general-$s$ residual-cosine threshold $c^*$, and mod-$2\pi$ uniqueness. Unconstrained 2D $(b_n-a,\pi-s_n,c_n)$ classification, oscillatory $c(b-a)$, and $\eta'$ curvature flip moved to `1AJ`. *(certified by `R001-134`)* |
| [`T001-135`](../tasks/T001-135.yaml) | `Ai:2020ptm#EQ-17`, `#LIMIT-04` | Uniform-in-$a$ window ratio bound and exact $\max(a,M)\to\infty$ / cluster-point classification under $|d|/(a+b)\to 0$ for equal cutoffs. Unequal cutoffs $M_1\ne M_2$ and nonzero charge density moved to `1AK`. *(certified by `R001-135`)* |
| [`T001-136`](../tasks/T001-136.yaml) | `Ai:2024cnp#EQ-18`, `#EQ-19`, `#ASSUMP-09`, `#LIMIT-08` | Hermitian trace-ratio convergence criterion, Perron–Frobenius graph limit, single-power equality, and connected-graph projector agreement. Unitary vs Wick-rotated traces, genuine non-vanishing denominator limits, spectral-gap rates, and disconnected graphs moved to `2AF`. *(certified by `R001-136`)* |
| [`T001-137`](../tasks/T001-137.yaml) | `Ai:2024cnp#LIMIT-05`, `Ai:2020ptm#LIMIT-03` | Compound-Poisson law existence/uniqueness, second moment, lattice/integer support, wrapping box excess, and $L\to\infty$ circle-to-line convergence. $d$-dimensional intensive-vs-extensive integrality scaling, infinite-line law $\nu_\infty$, and periodized density $g_L$ moved to `2AG`. *(certified by `R001-137`)* |

### Wave 13 maintenance (no task seeded)

- `T001_131.windows_agree_iff` docstring omits that the theorem is for unweighted ($f=1$) non-degenerate ($a<b$) windows (`claims.yaml` already clarifies $f=1$).
- `T001_132.lean` lacks `#CLAIM-04` `ProvenanceRecord`s for `curvature` and `minEnergy_massless` (linked in `claims.yaml`), and `T001_136.lean` lacks a `#LIMIT-08` `ProvenanceRecord` for `projectors_agree_iff`.
- `T001_134.lean` L16–17 header overstates that `c(b-a)` decides vanishing error without noting $c\to\infty$ and non-oscillatory hypotheses; `T001_135.fixed_window_remainders` docstring states positivity of the unshifted retained mass outside the theorem's conclusion (also noted in `R001-135`).

---

<a id="wave-14"></a>

## Wave 14 — Completed Follow-Ups (`T001-138`–`T001-145`)

All eight tasks from the Wave 13 audit are certified, `T001-141` after its fix `F001-141`.

| Task | Claim IDs | Scope and what remains |
| :--- | :--- | :--- |
| [`T001-138`](../tasks/T001-138.yaml) | `Ai:2020ptm#EQ-07`, `#ASSUMP-04`, `#LIMIT-02` | Punctured-denominator variable-tilt Bessel ratios (including $|n|=|m|$), individual $2\pi$- and $\pi$-periodic $C^1$ test subclasses, non-periodic windows, left-half-plane tilts, and variable-tilt correlator ratios. Continuum instanton-gas partition function stays in Tier 3D. *(certified by `R001-138`)* |
| [`T001-139`](../tasks/T001-139.yaml) | `Ai:2025quf#EQ-01`, `#EQ-02` | Centered fixed-endpoint joint $(N,\beta)$ limits (boundary-layer and interior), wrapping-window reductions, drift convergence iff, `ContDiffOn` pairings with exact endpoint-agreement iff, and Gaussian thermal winding averages (including cutoff-independent full period $L=\beta/2$). Continuum rotor path-integral measure stays in Tier 3B. *(certified by `R001-139`)* |
| [`T001-140`](../tasks/T001-140.yaml) | `Ai:2020ptm#EQ-29`, `#EQ-30`, `#CLAIM-04` | Full-circle differentiability and cusp classification for the minimized diagonal three-flavour potential, global uniqueness modulo periods, uniform strong-coupling angle convergence on $|q|\le\pi/2$, cubic linearization error bounds (`EQ-30`), and physical quark-mass cusp boundary. Status reassessment of `#EQ-30` moved to `1AL`; kinetic term & QCD→EFT matching stay in Tier 3D. *(certified by `R001-140`)* |
| [`T001-141`](../tasks/T001-141.yaml) / [`F001-141`](../tasks/F001-141.yaml) | `Ai:2020ptm#EQ-02`, `#EQ-12`, `#EQ-13`, `#ASSUMP-02` | Characterization of single-Bessel Wirtinger collapse ($\beta(r)=c\sqrt{r}$), unique positive finite-volume partition zeros on the alternating ray for odd cutoffs, smooth extension through $z=0$, massless $m\to 0^+$ limit (`F001-141` fixed missing non-vanishing residue hypothesis), and $[-L,L]^d$ box deficit. Interactions, determinants, and operator identification stay in Tier 3D. *(completed via `F001-141`; certified by `R-F001-141`)* |
| [`T001-142`](../tasks/T001-142.yaml) | `Ai:2025quf#EQ-06`, `#LIMIT-01` | Global attainment in Extensions, full 2D boundary-layer cluster-point classification around $(m_1=m_2, s=\pi, c\to\infty)$ across fixed nonzero slopes, zero slope ($a^2 \le \liminf c|b-a|$), and fixed $c$, plus Hessian eigenvalue zero-locus and anomaly-curvature sign flip across $c^*$. Finite-$c$ charged-pion coupling bridge moved to `1AP`. *(certified by `R001-142`)* |
| [`T001-143`](../tasks/T001-143.yaml) | `Ai:2020ptm#EQ-17`, `#LIMIT-04` | Unequal numerator/denominator cutoffs $M_1, M_2$, retained vs flattened quotients at nonzero charge density $\gamma$, explicit non-asymptotic retained error bound, and single-shift classification. Path-integral factorization stays in Tier 3D. *(certified by `R001-143`)* |
| [`T001-144`](../tasks/T001-144.yaml) | `Ai:2024cnp#EQ-18`, `#EQ-19`, `#ASSUMP-09`, `#LIMIT-08` | Wick-rotated vs unitary finite-dimensional trace ratios, genuine eventual-nonvanishing denominator convergence criteria, spectral-gap exponential error rates, simple top-modulus character limits, and connected-graph trivial-action classification. Continuum gauge-group integral and Yang–Mills path integral stay in Tier 3B. *(certified by `R001-144`)* |
| [`T001-145`](../tasks/T001-145.yaml) | `Ai:2024cnp#LIMIT-05`, `Ai:2020ptm#LIMIT-03` | Intensive vs extensive $d$-dimensional cube integrality scaling ($\phi(2\pi)$ and $\mathbb{P}(Q\in\mathbb{Z})$), infinite-line captured-charge law $\nu_\infty$ without `[IsFiniteMeasure μ]`, and periodized circle density $g_L$. Continuum 4D topological-charge density remains in Tier 3B/3D. *(certified by `R001-145`)* |

---

<a id="wave-15"></a>

## Wave 15 — Audited Tasks (`T001-146`–`T001-152`)

All seven Wave 15 tasks (`T001-146`–`T001-152`, with `T001-146` completed via `F001-146` / `R-F001-146`) are sorry-free, axiom-clean, and certified. Detailed audit findings are recorded in [`reports/formalization-audit-T001-146-152.md`](../reports/formalization-audit-T001-146-152.md).

| Task | Claim IDs | Scope and what remains |
| :--- | :--- | :--- |
| [`T001-146`](../tasks/T001-146.yaml) / [`F001-146`](../tasks/F001-146.yaml) | `Ai:2020ptm#EQ-06`, `#EQ-16`, `#EQ-29`–`#EQ-31`, `#EQ-35`, `#CLAIM-04`, `Ai:2024cnp#EQ-07`, `#EQ-15`, `Ai:2025quf#EQ-09`, `#CLAIM-01` | 15 Lean links added (6 file-as-namespace mistakes fixed inline by `R001-146`), supporting links and notes expanded by `F001-146`, `T001_126.guarded_eq` removed. Reassessment of the 16 `extracted` items carrying `lean_refs` moved to `1AW` (`T001-153`). *(completed via `F001-146`; certified by `R-F001-146`)* |
| [`T001-147`](../tasks/T001-147.yaml) | `Ai:2020ptm#EQ-16`, `#LIMIT-04` | All-order Hankel expansion of $\sqrt{2\pi x}e^{-x}I_n(x)$ and $I_n/I_0$ (polynomial in $n^2$), sharp $x^2-(e-1)x \le 1/12$ tail-bound iff, persistence, and implicit threshold $M_0$. Fixed-ratio $M/x=A>e$ crossing, explicit $M_0(x)$ bounds, $T=R$ before $M_0$, and uniformity in $n$ moved to `1AR` (`T001-154`). *(certified by `R001-147`)* |
| [`T001-148`](../tasks/T001-148.yaml) | `Ai:2020ptm#EQ-06`, `#EQ-19` | Arbitrary-$N_f$ sector and full sums, sum-first densities and bilinear relative fluctuation, open-RHP ray order-of-limits classification, and imaginary-axis non-convergence. Explicit `q ≠ 0` wrappers, $\bar n$ / $n-\bar n$ / cross variances, $\varepsilon = 0,\pi$ and variable tilts moved to `1AS` (`T001-155`). *(certified by `R001-148`)* |
| [`T001-149`](../tasks/T001-149.yaml) | `Ai:2020ptm#EQ-10`, `#EQ-11`, `#ASSUMP-05`, `#ASSUMP-06`, `#ASSUMP-07` | Direct convolution-to-recurrence derivation on $[0,\infty)$, `WeakAnsatz` and signed complex variants, Taylor reconstruction for normalized real symmetric weights, and flat-perturbation non-uniqueness. Formalizing the informal complex $\ell^1(\mathbb{Z})$ automatic-domination sketch (`T001_149.lean` L35–57) and non-symmetric reconstruction moved to `1AT` (`T001-156`). *(certified by `R001-149`)* |
| [`T001-150`](../tasks/T001-150.yaml) | `Ai:2025quf#CLAIM-01`, `#EQ-06`, `#LIMIT-01` | Finite-$c$ `Re K` zero iff on $\cos((u-v)/4)\neq 0$, $4\pi$-difference lift invariance, Lipschitz `K*`, principal-window error bounds, and $U_0 e^{iP}$ phase comparison. 2D boundary layer of `T001-142`, $s\in(-\pi,0)$, mirror minima, $c\le\min(a,b)$, and $A+B=0$ poles moved to `1AU` (`T001-157`). *(certified by `R001-150`)* |
| [`T001-151`](../tasks/T001-151.yaml) | `Ai:2025quf#EQ-12`, `#EQ-09`, `#EQ-10`, `#ASSUMP-03` | Full $N_f$-flavour auxiliary-field elimination, `s = ±1` covariance iff, $E''(0)=\chi$, $n=3$ $t=\pi$ cusp criteria, and `A=(1,1,1), C=1/4` witness. General-$N_f$ $t=\pi$ cusp criteria, kink sizes, full Hessian spectrum, sharp `1/24` constant, and minimized-energy error moved to `1AV` (`T001-158`). *(certified by `R001-151`)* |
| [`T001-152`](../tasks/T001-152.yaml) | `Ai:2024vfa#EQ-06`, `#CLAIM-01` | Arbitrary $N\times N$ / cyclic-algebra CS transgression and winding additivity, plus smooth periodic $SU(2)$ maps $U_k$ with `winding = k` and `csFunctional_shift = k`. Boundary-constant maps, $SU(N)$ ($N\ge 3$) embeddings, nonzero boundary-flux witnesses, and general-map integrality moved to `2AI` (`T001-159`). *(certified by `R001-152`)* |

### Wave 15 maintenance (no task seeded)

- **`ProvenanceRecord` contract (resolved by Option A):** `claims.yaml` is the single source of truth for full `lean_refs` lists; in-file `ProvenanceRecord`s cover headline declarations only (no 1-to-1 backfill needed for Wave 15's 26 records vs 96 `claims.yaml` links at `74c2a3d`). Updated `skills/lean-formalization/SKILL.md`, `skills/prose-verification/SKILL.md`, `tools/leanhep/prose.py` (`stale_extracted_status` finding), and `tools/leanhep/report.py` (status-drift note above the traceability matrix).
- **Stale `extracted` statuses with `lean_refs`:** 16 items across `Ai:2020ptm` (7: `#ASSUMP-02`, `#ASSUMP-04`, `#LIMIT-03`, `#LIMIT-04`, `#LIMIT-06`, `#LIMIT-08`, `#CLAIM-04`), `Ai:2024cnp` (6: `#LIMIT-05`, `#ASSUMP-09`, `#LIMIT-08`, `#DEF-02`, `#DEF-03`, `#CLAIM-06`), and `Ai:2024vfa` (3: `#LIMIT-04`, `#EQ-11`, `#CLAIM-02`) were still `extracted` despite carrying 2–47 `lean_refs` each. *(Resolved by `T001-153`: 14 reassessed; `Ai:2024cnp#DEF-02` and `#DEF-03` stay `extracted`.)*
- **Review disclosures (benign, recorded):** `R001-148` disclosed seeing `T001-148`'s one-line commit message before Stage 1, and `R001-151` disclosed reading parts of `T001-151` before Stage 1; both Stage-1 back-translations came from context-isolated subagents.

---

<a id="wave-16"></a>

## Wave 16 — Audited Tasks (`T001-153`–`T001-159`)

All seven tasks are certified, `T001-153` and `T001-158` after fixes. Findings are in [`reports/formalization-audit-T001-153-177.md`](../reports/formalization-audit-T001-153-177.md).

| Task | Claim IDs | Scope and what remains |
| :--- | :--- | :--- |
| [`T001-153`](../tasks/T001-153.yaml) / [`F001-153`](../tasks/F001-153.yaml) | 16 items of `1AW` | 14 statuses reassessed. `Ai:2024cnp#DEF-02` and `#DEF-03` stay `extracted`, since only a rotor analogue is formalized. *(certified by `R-F001-153`)* |
| [`T001-154`](../tasks/T001-154.yaml) | `Ai:2020ptm#EQ-16`, `#LIMIT-04` | Tail crossings on fixed rays, bounds on $M_0(x)$, equality cases, growing-order Bessel limits. The leading constant of $M_0$ near its root is open; no sequel seeded. *(certified by `R001-154`)* |
| [`T001-155`](../tasks/T001-155.yaml) | `Ai:2020ptm#EQ-06`, `#EQ-19` | Variances, axis guards, full tilt classification at fixed cutoff. A regulator width growing with the volume moved to `T001-182`. *(certified by `R001-155`)* |
| [`T001-156`](../tasks/T001-156.yaml) | `Ai:2020ptm#EQ-10`, `#EQ-11`, `#ASSUMP-05`–`#ASSUMP-07` | Automatic domination for complex $\ell^1(\mathbb{Z})$ semigroups, weak and signed reconstruction. Deriving convolution from a gauge model continues in `T001-190`. *(certified by `R001-156`)* |
| [`T001-157`](../tasks/T001-157.yaml) | `Ai:2025quf#CLAIM-01`, `#EQ-06`, `#LIMIT-01` | Two-dimensional boundary layer for `Re K`, mirror minima, weak coupling, poles. The $c^2$ limit on the upper branch and $2\pi$ lifts for $s>\pi$ are not stated; no sequel seeded. *(certified by `R001-157`)* |
| [`T001-158`](../tasks/T001-158.yaml) / [`F001-158`](../tasks/F001-158.yaml) | `Ai:2025quf#EQ-12`, `#EQ-09`, `#EQ-10`, `#ASSUMP-03` | General-$N_f$ cusps, eigenvalue bounds, constant $1/24$, global energy gap. Definiteness at arbitrary minimizers and minimizer shifts for $\lvert t\rvert\ge\pi/2$ are open; no sequel seeded. *(certified by `R-F001-158`)* |
| [`T001-159`](../tasks/T001-159.yaml) | `Ai:2024vfa#EQ-06`, `#CLAIM-01` | Boundary-constant $SU(2)$ maps, $SU(N)$ embeddings, boundary flux, homotopy invariance. Integrality for a general smooth map is **not** proved (candidate below). *(certified by `R001-159`)* |

---

<a id="wave-17"></a>

## Wave 17 — Audited Tasks, Promoted from Tier 3 (`T001-160`–`T001-177`)

Seeded on 2026-12-26. All are certified; `T001-165`, `T001-166`, `T001-171` and `T001-176` after fixes. Each task replaces part of a Tier 3 item by a finite-dimensional, one- or two-dimensional, lattice, or pointwise-calculus statement. The continuum statement stays deferred, so a completed task supports at most `partially_proved` for it.

| From | Task | Claim IDs | Narrowed target | What remains |
| :--- | :--- | :--- | :--- | :--- |
| 3E | [`T001-160`](../tasks/T001-160.yaml) | `Ai:2020ptm#EQ-20` | 't Hooft symbols and pointwise duality | Parity map between the two fields |
| 3E | [`T001-161`](../tasks/T001-161.yaml) | `Ai:2020ptm#EQ-20`, `#EQ-22` | Charge and zero-mode norm integrals | Several centres, finite volume |
| 3E | [`T001-162`](../tasks/T001-162.yaml) | `Ai:2020ptm#EQ-22`, `Ai:2024cnp#EQ-03` | Zero-mode equation and leading mass singularity | Continuum resolvent |
| 3A | [`T001-163`](../tasks/T001-163.yaml) | `Ai:2024cnp#EQ-03`–`#EQ-05`, `#CLAIM-02`, `Ai:2020ptm#EQ-01` | Finite block model of the dilute-gas propagator | Splitting as a function of separation |
| 3A | [`T001-164`](../tasks/T001-164.yaml) | `Ai:2022htq#EQ-01`, `Ai:2020ptm#EQ-08`, `Ai:2024cnp#EQ-14` | Convolution law from 2D U(1) lattice gauge theory | Size dependence of the convolution error, Wilson weight for all sizes, derivation from link integrals: `T001-190` |
| 3A / 3B | [`T001-165`](../tasks/T001-165.yaml) | `Ai:2024cnp#EQ-01`, `#EQ-02`, `#EQ-13`, `Ai:2020ptm#EQ-14`, `#EQ-15`, `#EQ-17` | Window observables and limit orders in that model | Other regulators: `T001-182`; conditional weights: `T001-184`; two angles: `T001-185`; Wilson limits: `T001-190` |
| 3B | [`T001-166`](../tasks/T001-166.yaml) | `Ai:2022htq#CLAIM-01`, `#EQ-07`, `#CLAIM-02` | Boundary data, large T and the vertex phase | Derivation of the vertex insertion and choice of cut index: `T001-191` |
| 3B | [`T001-167`](../tasks/T001-167.yaml) | `Ai:2024cnp#CLAIM-04`, `#CLAIM-05` | Endpoint data vs flux through timelike sides | Non-Abelian case |
| 3B / 3C | [`T001-168`](../tasks/T001-168.yaml) | `Ai:2024cnp#EQ-16`, `#EQ-17`, `Ai:2024vfa#EQ-15`, `#EQ-16` | Smeared Gauss generator with surface term | Torus-compatible fields with nonperiodic generators: `T001-187` |
| 3C | [`T001-169`](../tasks/T001-169.yaml) | `Ai:2024vfa#CLAIM-03` | Classical preservation of the Gauss constraint | Hermitian torus example and the quantum constraint: `T001-187` |
| 3B | [`T001-170`](../tasks/T001-170.yaml) | `Ai:2024cnp#EQ-18`, `#EQ-19` | Haar-averaged projector for compact groups | Transfer operators of infinite rank |
| 3C | [`T001-171`](../tasks/T001-171.yaml) | `Ai:2024vfa#EQ-07`, `#DEF-03`–`#DEF-05` | Topological density as a divergence, box integral | Integrality for general non-Abelian transition functions (candidate below) |
| 3C | [`T001-172`](../tasks/T001-172.yaml) | `Ai:2024vfa#CLAIM-01`, `#EQ-07` | Constant and twisted fluxes on T⁴ | Link to the density integral of `T001-171` |
| 3C / 3D | [`T001-173`](../tasks/T001-173.yaml) | `Ai:2024vfa#EQ-08`, `#EQ-10`, `#EQ-12`, `#EQ-14`, `Ai:2020ptm#DEF-06` | First variation of Chern–Simons and rephasing | Nonperiodic transformations: `T001-187` |
| 3D | [`T001-174`](../tasks/T001-174.yaml) | `Ai:2020ptm#EQ-33`, `#EQ-34`, `#CLAIM-07` | 1D rephasing with operator domains | Different angle sums with a nonconstant potential: `T001-186` |
| 3C | [`T001-175`](../tasks/T001-175.yaml) | `Ai:2024vfa#ASSUMP-06`–`#ASSUMP-09`, `#EQ-09`, `#EQ-11` | Gauge-slice inner product and δ normalization | Nontrivial bundles, Faddeev–Popov determinant |
| 3D | [`T001-176`](../tasks/T001-176.yaml) | `Ai:2020ptm#EQ-21`, `#EQ-23`, `#EQ-25`, `#EQ-26`, `#EQ-36` | Torus Dirac modes and contour rotation | Review `R-F001-176`; an $L^2$ operator with domain |
| 3D | [`T001-177`](../tasks/T001-177.yaml) | `Ai:2020ptm#CLAIM-06` | Which observables mix Bloch angles | A physical evolution that changes the angle |

**Not promoted** (no narrowed target chosen): the collective-coordinate weight `Ai:2020ptm#DEF-01`, the semiclassical WKB prefactor behind `#EQ-32`, determinants and the nonzero spectrum in instanton backgrounds, continuum path-integral measures, QCD-to-chiral-EFT matching, the kinetic term, and the one-loop neutron EDM conclusion. Items of 3A–3D that already have finite-model coverage from earlier waves were not seeded again.

---

<a id="wave-18"></a>

## Wave 18 — Questions That Bear on a Verdict (`T001-178`–`T001-193`)

Seeded on 2026-12-28 from the [audit of Waves 16 and 17](../reports/formalization-audit-T001-153-177.md). Earlier waves mostly tested consequences of the papers' arguments. This wave extracts the arguments themselves and tests their premises. The audit lists, for each question, which result would favour the papers and which would count against them.

### 18A. Extract the missing arguments (first)

The registry covers none of `cpconservation.tex` L207–319 and L690–1201, `reply_to_recents.tex` L168–379, and `torus.tex` L653–702 and L884–1016.

| Task | Claim IDs | Question | Depends on |
| :--- | :--- | :--- | :--- |
| [`T001-178`](../tasks/T001-178.yaml) | new items | Extract the arguments on topological quantization, the contour and finite spacetimes | — |
| [`T001-179`](../tasks/T001-179.yaml) | new items | Extract the arguments on changes of the transition function, Minkowski space and the appendix | — |
| [`T001-180`](../tasks/T001-180.yaml) | new items | Extract the reply sections on factorization, the partition function and boundary data | — |
| [`T001-181`](../tasks/T001-181.yaml) | new items | Extract the effective-theory and objections sections | — |

### 18B. Order of limits and boundary data

| Task | Claim IDs | Question | Depends on |
| :--- | :--- | :--- | :--- |
| [`T001-182`](../tasks/T001-182.yaml) | `Ai:2024cnp#EQ-01`, `#EQ-13`, `Ai:2020ptm#EQ-04`, `#EQ-14` | Window observables for general charge regulators, including widths that grow with the volume | `T001-165`, `T001-28` |
| [`T001-183`](../tasks/T001-183.yaml) | `Ai:2024cnp#EQ-01`, `#EQ-02`, `#EQ-07`, `#CLAIM-03` | Fixed-charge and regulated expectations for a general free-energy density | `T001-102` |
| [`T001-184`](../tasks/T001-184.yaml) | `Ai:2024cnp#EQ-08`, `#EQ-10`, `#EQ-13`, `#ASSUMP-04`, `#ASSUMP-05`, `Ai:2020ptm#EQ-14`, `#EQ-15` | Conditional weights of the window charge given the interface holonomy | `T001-165` |
| [`T001-185`](../tasks/T001-185.yaml) | `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03`, `Ai:2020ptm#EQ-18`, `#LIMIT-06` | Different angles inside and outside a region, and growing regions | `T001-165`, `T001-103` |
| [`T001-188`](../tasks/T001-188.yaml) | `Ai:2024cnp#EQ-01`, `#EQ-02`, `Ai:2020ptm#CLAIM-01` | Weight of bounded charge, and exchange of the sector sum with a limit | `T001-178`, `T001-180`, `T001-164` |
| [`T001-189`](../tasks/T001-189.yaml) | `Ai:2024cnp#EQ-01`, `#EQ-02` | Connected integration cycles and the order of limits in finite dimensions | `T001-178` |
| [`T001-190`](../tasks/T001-190.yaml) | `Ai:2020ptm#EQ-08`, `#EQ-14`, `Ai:2024cnp#EQ-02`, `#EQ-14` | Wilson weight from link integrals, and the size dependence of the convolution law | `T001-164`, `T001-165` |
| [`T001-191`](../tasks/T001-191.yaml) | `Ai:2022htq#EQ-07`, `#CLAIM-02`, `Ai:2024cnp#EQ-07` | Vertex phase from zero-mode counting, with different cut indices | `T001-166`, `T001-163` |
| [`T001-192`](../tasks/T001-192.yaml) | `Ai:2024cnp#EQ-01`, `#EQ-13`, `#LIMIT-04`, `#LIMIT-06` | Boundary data and a local angle term in $d$-dimensional lattice models | `T001-184` |

### 18C. Canonical quantization

| Task | Claim IDs | Question | Depends on |
| :--- | :--- | :--- | :--- |
| [`T001-186`](../tasks/T001-186.yaml) | `Ai:2024vfa#CLAIM-02`, `#EQ-12`, `#EQ-13`, `#EQ-14`, `#LIMIT-04` | Invariant states and spectra in U(1) models with variable transition phase | `T001-179`, `T001-174` |
| [`T001-187`](../tasks/T001-187.yaml) | `Ai:2024vfa#EQ-12`, `#EQ-14`, `#EQ-16`, `#CLAIM-03`, `#LIMIT-05` | Boundary-changing constraints and the Hamiltonian for SU(2) fields on a box | `T001-186`, `T001-173`, `T001-169` |

### 18D. Maintenance

| Task | Claim IDs | Question | Depends on |
| :--- | :--- | :--- | :--- |
| [`T001-193`](../tasks/T001-193.yaml) | registry | Correct notes and links that no longer match the Lean statements | — |

**Suggested order:** `T001-178`–`T001-180`, then `T001-186`, `T001-184`, `T001-182` and `T001-183`. `T001-187` and `T001-192` are the hardest and may need to be split.

### Approved anomalies

- [`ANOM-001-19`](../anomalies/ANOM-001-19.yaml) → [`T001-194`](../tasks/T001-194.yaml): sector weights, sector sums and both limit orders (`reply_to_recents.tex` L187–305).
- [`ANOM-001-20`](../anomalies/ANOM-001-20.yaml) → [`T001-195`](../tasks/T001-195.yaml): sign of the regulated determinant ratio and the reference angle.
- [`ANOM-001-21`](../anomalies/ANOM-001-21.yaml) → [`T001-196`](../tasks/T001-196.yaml): both limit orders for local second moments in the dilute gas (`reply_to_recents.tex` L92).
- [`ANOM-001-22`](../anomalies/ANOM-001-22.yaml) → [`T001-197`](../tasks/T001-197.yaml): the final short-time kernel in the time-slice product (`torus.tex` L945–977).
- [`ANOM-001-23`](../anomalies/ANOM-001-23.yaml) → [`T001-198`](../tasks/T001-198.yaml): pseudoscalar masses, coupling hierarchy and three-form correlator (`cpconservation.tex` L759–1079).

### Audit candidates not seeded (2026-12-28)

- **Winding of general maps:** integrality of the winding integral for every smooth periodic or boundary-constant map to $SU(2)$, and of the four-torus charge for general transition functions (`Ai:2024vfa#CLAIM-01`, gap from `T001-159` / `T001-171`). Both sides of the dispute accept it.
- **Gauge step at `torus.tex` L671:** a possible derivation gap. Re-evaluated after `T001-179`, `T001-186` and `T001-187`; the full Hamiltonian evolution test on `T001-187`'s 2D plane model is promoted below as `T001-202`.
- **Massive-correlator susceptibility:** `cpconservation.tex` L1121–1135 agrees with a constant subvolume susceptibility only for $m_K\to0$, and its printed cutoff has an inverted exponent. Promoted below as `T001-199` after `T001-181`.
- The four candidates of 2026-12-24 above remain open.

---

<a id="wave-19"></a>

## Wave 19 — Focused Follow-Ups from Wave 18 & `T001-180`/`T001-181` Extractions (`T001-199`–`T001-203`)

Seeded on 2026-12-29 after auditing tasks and reviews closed in the last 24 hours (`T001-180`, `T001-181`, `F001-182`, `T001-187`, `T001-188`, `T001-193`, `F001-195`, `T001-197`, `T001-198`, and reviews `R001-180`, `R001-181`, `R-F001-182`, `R001-186`–`R001-190`, `R001-192`, `R001-193`, `R-F001-195`, `R001-196`–`R001-198`; all Wave 18 tasks except `T001-183` are now certified). Each task asks a single focused question following `skills/topic-admin/SKILL.md` §3.

### Tier 1 — Analytic & Algebraic Targets (`T001-199`–`T001-201`)

| Task | Claim IDs | Question | Status |
| :--- | :--- | :--- | :--- |
| [`T001-199`](../tasks/T001-199.yaml) | `Ai:2024cnp#EQ-98`–`#EQ-101`, `#CLAIM-131`–`#CLAIM-135` | Evaluate the 4D Gaussian-windowed massive-correlator susceptibility integral (`cpconservation.tex` L1121–1135), compare against the printed `Ei(-z)` formula and inverted exponent, and classify its $R m_K \to 0$ vs $R m_K \to \infty$ limits. | *completed; certified by `R001-199` (sharp-window gap moved to `T001-204`)* |
| [`T001-200`](../tasks/T001-200.yaml) | `Ai:2024cnp#EQ-105`, `#EQ-106`, `#CLAIM-136`–`#CLAIM-140` | Determine the two-flavour axial-phase allocation eliminating neutral-pion mixing at linear vs exact nonlinear order, and compare the resulting CP-odd mass perturbation under the two phase-placement prescriptions. | *completed; certified by `R001-200` (three-flavour phase allocation moved to `T001-205`)* |
| [`T001-201`](../tasks/T001-201.yaml) | `Ai:2024cnp#EQ-96`, `#EQ-97`, `#CLAIM-125`–`#CLAIM-130` | Compute the mean topological charge density and disconnected vs connected second moments in the Bessel sector sum vs fixed-flux sector (`cpconservation.tex` L1095–1102). | *completed; certified by `R001-201`* |

### Tier 2 — Operator & Lattice Toy Models (`T001-202`–`T001-203`)

| Task | Claim IDs | Question | Status |
| :--- | :--- | :--- | :--- |
| [`T001-202`](../tasks/T001-202.yaml) | `Ai:2024vfa#CLAIM-03`, `#EQ-12`, `#EQ-14`, `#EQ-16` | Test whether the conjugated boundary-changing constraint $G_s$ commutes with a full electric-plus-magnetic Hamiltonian $H = E^2 + V$ and preserves its kernel under finite-time evolution on `T001-187`'s 2D plane model. | *completed; certified by `R001-202`* |
| [`T001-203`](../tasks/T001-203.yaml) / [`F001-203`](../tasks/F001-203.yaml) | `Ai:2024cnp#EQ-88`–`#EQ-94`, `#CLAIM-121`–`#CLAIM-130` | Extend `T001-198`'s single-edge zero-flux Gaussian three-form model to an $N$-site chain and evaluate the $\epsilon \to 0^+$ site correlator and subvolume vs full-volume susceptibility scaling. | *completed via `F001-203`; certified by `R-F001-203` (coupled $\eta'$–three-form model moved to `T001-206`)* |

### Tier 3 Additions from `T001-180` & `T001-181` Extractions
- Continuum Lefschetz-thimble / integration-contour prose (`Ai:2024cnp#CLAIM-08`–`#CLAIM-43`), continuum PCAC / anomalous Ward-identity operator derivations (`Ai:2024cnp#EQ-102`–`#EQ-104`, `#EQ-107`, `#CLAIM-142`–`#CLAIM-149`), and summary physical-conclusion claims (`Ai:2022htq#CLAIM-03`–`#CLAIM-08`) remain deferred in Tier 3.

---

<a id="wave-20"></a>

## Wave 20 — Focused Follow-Ups from Wave 19 (`T001-204`–`T001-206`)

Seeded on 2026-12-30 after auditing Wave 19 (`T001-199`–`T001-203`, `R001-199`, `R001-200`). *(Updated 2027-01-01: all three are certified, `T001-206` after `F001-206`. The [audit](../reports/formalization-audit-T001-178-206.md#wave-20) lists one scope gap for each; follow-ups are in [Wave 21](#wave-21).)*

### Tier 1 — Analytic & Algebraic Targets (`T001-204`–`T001-205`)

| Task | Claim IDs | Question | Status |
| :--- | :--- | :--- | :--- |
| [`T001-204`](../tasks/T001-204.yaml) | `Ai:2024cnp#EQ-98`, `#EQ-99`, `#CLAIM-132`–`#CLAIM-135` | Evaluate the massive-correlator susceptibility $\chi_0 p^2/(p^2 + m_K^2)$ on a sharp spatial window $[-R, R]$ (1D) vs `T001-199`'s smooth Gaussian window, comparing the exact large-$R m_K$ decay rate ($e^{-m_K R}$ vs algebraic $2/z$) and small-$R m_K$ limit. | *completed; certified by `R001-204`* |
| [`T001-205`](../tasks/T001-205.yaml) | `Ai:2024cnp#EQ-105`, `#EQ-106` | Determine the three-flavour ($m_u, m_d, m_s > 0$) axial-phase allocation eliminating neutral meson mixing at linear order (reduced-mass coefficient $(m_u^{-1} + m_d^{-1} + m_s^{-1})^{-1}$; the title names `#CLAIM-150`, which is about the cubic coupling and is now `T001-222`) and classify the exact nonlinear Dashen condition at $\bar\alpha = \pi$. | *completed; certified by `R001-205`* |

### Tier 2 — Coupled Lattice Toy Model (`T001-206`)

| Task | Claim IDs | Question | Status |
| :--- | :--- | :--- | :--- |
| [`T001-206`](../tasks/T001-206.yaml) | `Ai:2024cnp#EQ-88`–`#EQ-94`, `#CLAIM-119`, `#CLAIM-120`, `#CLAIM-131` | Couple a massive scalar field $\eta'_i$ to `T001-203`'s $N$-site zero-flux divergence $(D L)_i$ and determine the exact $\eta'$ mass-squared shift across zero vs nonzero modes and the resulting subvolume vs full-volume susceptibility. | *completed via `F001-206`; certified by `R-F001-206` (kinetic term moved to `T001-223`)* |

---

<a id="wave-21"></a>

## Wave 21 — Registered Text for Both Sides, and Tests of Three Premises (`T001-207`–`T001-225`)

Seeded on 2027-01-01 from the [audit of Waves 18 to 20](../reports/formalization-audit-T001-178-206.md). The five papers that dispute Ai et al. are pinned in `literature/sources.lock.json`; until now the topic knew them only through the reply. Each task asks one question and accepts any outcome. None is a statement about continuum QCD.

### Literature and bookkeeping

| Task | Source | Scope | Status |
| :--- | :--- | :--- | :--- |
| [`T001-207`](../tasks/T001-207.yaml) | `Bhattacharya:2025qsk` | Boundary conditions, superselection, fixed charge | *completed; certified by `R001-207`* |
| [`T001-208`](../tasks/T001-208.yaml) / [`F001-208`](../tasks/F001-208.yaml) | `Khoze:2025auv` | Connected correlators, order of limits, supersymmetric examples | *fix `F001-208` merged (`R-F001-208` open)* |
| [`T001-209`](../tasks/T001-209.yaml) | `Aghaie:2026pkf` | Rotor and pendulum, winding cutoff, superselection | *completed; certified by `R001-209`* |
| [`T001-210`](../tasks/T001-210.yaml) | `Kobakhidze:2026ymc` | Boundary variables and charge quantization in a finite volume | *merged (`R001-210` open)* |
| [`T001-211`](../tasks/T001-211.yaml) | `Benabou:2025viy` | Order of limits, chiral Lagrangian, superposition of angles | *completed; certified by `R001-211`* |
| [`T001-212`](../tasks/T001-212.yaml) | `Ai:2024cnp`, `reply_to_recents.tex` L60–168 | Rotor comparison, boundary data, canonical conditions | *merged (`R001-212` open)* |
| [`T001-213`](../tasks/T001-213.yaml) | `Ai:2024cnp`, `Ai:2024vfa`, `Ai:2022htq` | Link registered items to existing Lean results; note on `#CLAIM-150` | *completed* |

### Calculations

| Task | Claim IDs | Question | Status |
| :--- | :--- | :--- | :--- |
| [`T001-214`](../tasks/T001-214.yaml) | `Ai:2024cnp#CLAIM-13`, `#CLAIM-14` | Probability of finite total action in infinite-volume lattice measures, and the effect of conditioning on it | *completed; certified by `R001-214`* |
| [`T001-215`](../tasks/T001-215.yaml) | `Ai:2024cnp#CLAIM-03` | First $1/V$ correction to fixed-charge expectations | *completed; certified by `R001-215`* |
| [`T001-216`](../tasks/T001-216.yaml) | `Ai:2024cnp#EQ-07`, `#CLAIM-03` | Two-flavour chiral sector weights in both orders of limits | *completed; certified by `R001-216`* |
| [`T001-217`](../tasks/T001-217.yaml) | `Ai:2024cnp#CLAIM-12`, `#CLAIM-18`, `#CLAIM-21`, `#CLAIM-22` | Normalized expectations on a connected domain with growing barriers | *completed; certified by `R001-217`* |
| [`T001-218`](../tasks/T001-218.yaml) | `Ai:2024cnp#CLAIM-74`, `#CLAIM-75`, `#CLAIM-77`, `#CLAIM-78` | Long-time form of fixed-winding and fixed-angle amplitudes | *completed; certified by `R001-218`* |
| [`T001-219`](../tasks/T001-219.yaml) | `Ai:2022htq#CLAIM-01` | Response of a local charge density in 4D SU(2) lattice gauge theory at strong coupling | *completed; certified by `R001-219`* |
| [`T001-220`](../tasks/T001-220.yaml) | `Ai:2024vfa#CLAIM-03`, `#EQ-15`, `#EQ-16` | SU(2) chain with independent or identified endpoint transformations | *completed; certified by `R001-220`* |
| [`T001-221`](../tasks/T001-221.yaml) | `Ai:2024vfa#CLAIM-09`, `#CLAIM-17` | SO(3) gauge fields on a circle: states and spectrum for each phase | *completed; certified by `R001-221`* |
| [`T001-222`](../tasks/T001-222.yaml) | `Ai:2024cnp#CLAIM-150`, `#EQ-73` | Cubic pseudoscalar coefficient for two and three flavours | *completed; certified by `R001-222`* |
| [`T001-223`](../tasks/T001-223.yaml) | `Ai:2024cnp#CLAIM-120`, `#CLAIM-131` | Pseudoscalar with a kinetic term coupled to a zero-flux field | *completed; certified by `R001-223`* |
| [`T001-224`](../tasks/T001-224.yaml) | `Kobakhidze:2026ymc` | BPST charge inside a finite ball against the printed formula | *open (needs `T001-210`)* |
| [`T001-225`](../tasks/T001-225.yaml) | `Kobakhidze:2026ymc`, `Bhattacharya:2025qsk` | Open 2D U(1) window with an integer boundary variable | *open (needs `T001-210`)* |

### Approved anomalies

- [`ANOM-001-24`](../anomalies/ANOM-001-24.yaml) → [`T001-226`](../tasks/T001-226.yaml): fixed-cutoff large-$\beta$ asymptotic and logarithmic limit of the dilute-gas pendulum partition function (`Aghaie:2026pkf`, `revised_manuscript.tex` L830–885).

### Audit candidates not seeded (2027-01-01)

- **Sharp ball in four dimensions.** Separates the window shape from the dimension in `T001-199` and `T001-204`. Small effect on the central question.
- **Conditional distributions of fixed-charge limits** for general $d$-dimensional lattice models, extending `T001-184` and `T001-192`. Too large for one task.
- **Further sources:** `Ringwald:2026apz`, `Albandea:2024fui`, after the first five.

---

<a id="wave-22"></a>

## Wave 22 — Focused Tests of Newly Extracted Disputing Papers (`T001-227`–`T001-231`)

Seeded on 2027-01-01 after certification of `T001-207` (`Bhattacharya:2025qsk`), `T001-209` (`Aghaie:2026pkf`), `T001-211` (`Benabou:2025viy`), and `T001-214`–`T001-223`. Each task asks one focused question.

### Tier 1 — Analytic & Algebraic Targets (`T001-227`–`T001-229`)

| Task | Claim IDs | Question | Depends on |
| :--- | :--- | :--- | :--- |
| [`T001-227`](../tasks/T001-227.yaml) | `Aghaie:2026pkf#EQ-12`–`#EQ-19` | Formalize the Dirichlet Green function on $[0, \beta]$ and integrated momentum/spectral-series second moment of the quantum rotor, comparing fixed-cutoff time-first (`#EQ-17`) vs sum-first (`#EQ-18`) and contact term (`#EQ-19`). | `T001-209` |
| [`T001-228`](../tasks/T001-228.yaml) | `Benabou:2025viy#EQ-16`–`#EQ-21` | Formalize the 1D two-charge dipole analogue in a background field (`#EQ-16`–`#EQ-21`), compute the field energy and relative Hamiltonian, and determine how the $\theta$-dependent linear confining force depends on the sign of $x_2 - x_1$. | `T001-211` |
| [`T001-229`](../tasks/T001-229.yaml) | `Benabou:2025viy#EQ-28`–`#EQ-31`, `Bhattacharya:2025qsk#EQ-02`, `#EQ-03` | Test cluster-decomposition factorization for a superposition of $\theta$-superselection sectors against block-diagonal gauge-invariant observables. | `T001-207`, `T001-211` |

### Tier 2 — Pendulum & Chiral Auxiliary-Density Toy Models (`T001-230`–`T001-231`)

| Task | Claim IDs | Question | Depends on |
| :--- | :--- | :--- | :--- |
| [`T001-230`](../tasks/T001-230.yaml) | `Aghaie:2026pkf#EQ-25`–`#EQ-27`, `#EQ-37`–`#EQ-39`, `#EQ-44`–`#EQ-47` | Formalize the pendulum lowest-band model $E_0(\theta) = E_* - 2\Delta\cos\theta$ and localized-well shift basis, proving Fourier-projection recovery of the Bessel weight (`#EQ-37`–`#EQ-38`), $\theta$-mixture (`#EQ-39`), and spectral subtraction (`#EQ-47`). | `T001-209` |
| [`T001-231`](../tasks/T001-231.yaml) | `Benabou:2025viy#EQ-11`–`#EQ-13` | Formalize the saddle-point elimination of the auxiliary topological density $q$ in the chiral determinant-interaction model (`#EQ-11`–`#EQ-13`) and determine how the stationary value of $q$ and $\eta'$ mass shift depend on $\bar\theta$. | `T001-211` |

---

## Tier 3 — Deferred / Continuum QFT & Path-Integral Prose

These extracted items belong to infinite-dimensional continuum QFT, 4D path integrals, or non-Abelian principal-bundle geometry and are **not** direct Lean 4 formalization targets unless narrowed to a specific finite-dimensional counterexample (as done in `T001-29`):

*(Wave 17 added finite-model or classical coverage for many items below, and Wave 18 adds more. An item stays here for its continuum statement; `claims.yaml` holds its status.)*

### 3A. Dilute Instanton Gas & Fermion Propagator Expansions (`Ai:2024cnp`)
- `Ai:2024cnp#DEF-01` — Instanton/anti-instanton count constraint $n - \bar n = \Delta n$.
- `Ai:2024cnp#EQ-03`, `#EQ-04`, `#EQ-05`, `#EQ-06`, `#EQ-07`, `#CLAIM-02` — Single-instanton and dilute-gas Dirac zero-mode propagators, free massive propagator away from instanton centers, 1-flavour dilute-gas Bessel weight, and continuum propagator derivation behind the volume-first correlator `#EQ-07` (whose algebraic Bessel-sum limit matches `T001-102`, tracked for linking in `1AL`). *(The physical instanton derivation of `eq:Ansatz0` and the convolution law in `#EQ-14`, `#EQ-15`, `Ai:2022htq#EQ-01`, `#EQ-02` from `T001-30`/`T001-55`/`T001-60`/`T001-70` and of the exterior Bessel kernel `K` in `Ai:2024cnp#EQ-08`–`#EQ-13`, `Ai:2025quf#EQ-11` from `T001-56`/`T001-61` also remain deferred here.)*

### 3B. Continuum 4D Yang–Mills Path Integrals & Open-Boundary Prescriptions
- `Ai:2022htq#CLAIM-01`, `#EQ-07`, `#CLAIM-02` — Large-$T$ path-integral prescription with open boundary conditions and matching of the effective 't Hooft vertex phase $\xi$. *(Field-eigenstate path-integral representations behind `Ai:2022htq#EQ-04`–`#EQ-06` in `T001-58`/`T001-65`/`T001-75` and the continuum Euclidean path-integral functional-measure construction of the 1D rotor behind `Ai:2025quf#EQ-01` remain deferred here.)*
- `Ai:2024cnp#EQ-01`, `#EQ-02`, `#CLAIM-01` — Formal continuum infinite-volume-first vs finite-volume pure-gauge-boundary path-integral definitions and the physical CP inference of `#CLAIM-01` at L198. *(Continuum 4D path-integral factorization in `T001-62`/`T001-71`, cluster decomposition `#ASSUMP-04` in `#EQ-10` from `T001-64`/`T001-73`/`T001-80`, and 4D Yang–Mills correlator renormalization / continuum limits in `#DEF-02`, `#DEF-03`, `#CLAIM-03` from `T001-63`/`T001-68`/`T001-72`/`T001-78` remain deferred here.)*
- `Ai:2024cnp#CLAIM-04`, `#CLAIM-05`, `#EQ-16`, `#EQ-17`, `#EQ-18`, `#EQ-19` — Open-boundary Yang–Mills surface data and non-Abelian timelike-boundary flux (`#CLAIM-05`), distributional $\delta^3$ Yang–Mills canonical commutator (`#EQ-16`), smeared Gauss generator with surface term, formal gauge-invariant projector integral over $\omega$, and Yang–Mills path integral from the unrestricted projector.

### 3C. 4D Torus ($T^4$) Bundle Geometry & Functional-Integral Inner Products (`Ai:2024vfa`)
- `Ai:2024vfa#DEF-03`, `#DEF-04`, `#DEF-05`, `#EQ-06`, `#EQ-07`, `#CLAIM-01` — Transition functions on opposite $T^4$ faces, temporal transition winding $\nu(U; S)$, 3D Chern–Simons functional $W[A]$, continuum gauge shift `#EQ-06`, degree integrality `#CLAIM-01`, and $\frac{1}{16\pi^2}\int_{T^4} F\tilde F \in \mathbb{Z}$. *(Concrete finite-dimensional checks of the Chern–Simons shift and periodic face cancellation were formalized in `T001-29` and extended to $N\times N$ matrices and nonzero-winding $SU(2)$ maps in `2AH` / `T001-152`.)*
- `Ai:2024vfa#EQ-08`, `#EQ-09`, `#EQ-10`, `#EQ-12`–`#EQ-16`, `#CLAIM-03` — Functional-integral inner product restricted to the gauge slice, continuum functional derivatives and $\delta W/\delta A = gB/(8\pi^2)$ (`#EQ-08`, `#EQ-10`, `#EQ-12`–`#EQ-14`), temporal-gauge Gauss law $(D\cdot E)^a\Psi = 0$, smeared Gauss generator with surface flux, and continuum Noether commutation $[H, Q(\Omega)]=0$ (`#CLAIM-03`). *(Algebraic/1D-line models for `#EQ-08`/`#EQ-10`/`#EQ-12`–`#EQ-14` were formalized in `T001-38`/`T001-49`/`T001-50`/`T001-124`, and finite-graph discrete IBP/kernel invariance for `#EQ-15`/`#EQ-16`/`#CLAIM-03` in `T001-39`/`41`/`51`/`53`/`54`; continuum functional operators, 4D gauge-orbit derivatives, physical Hamiltonian domains, gauge-fixing `#ASSUMP-06`/`#ASSUMP-07`, temporal-gauge physical inner products `#ASSUMP-08`/`#ASSUMP-09`, and non-normalizable gauge-field $\delta(\theta^{(i)} - \theta^{(j)})$ overlaps in `#EQ-11`/`#CLAIM-02`/`Ai:2024cnp#CLAIM-06`/`#CLAIM-07` from `T001-66`/`T001-67`/`T001-76`/`T001-77` remain deferred.)*

### 3D. Instanton Backgrounds, Determinants & EFT Matching (`Ai:2020ptm`, `Ai:2025quf`)
- `Ai:2020ptm#EQ-20`, `#EQ-22`, `#DEF-01`, `#EQ-01` — BPST fields, their zero modes and regulated propagators, the collective-coordinate weight $\kappa$, and the dilute-gas fermion propagator. *(The instanton-gas sector sums and physical operator/density identifications behind `#EQ-02`–`#EQ-07`, `#EQ-12`, `#EQ-13`, `#EQ-18`, `#EQ-19` enter Tier 1/2 tasks as inputs.)*
- `Ai:2020ptm#EQ-24`, `#EQ-28`, `#DEF-02` — Chiral anomaly, determinant phases and their continuation to Minkowski space. *(`#DEF-02` supplies the total mass phase $\bar\alpha$ and determinant moduli, which enter Lean results as parameters.)*
- `Ai:2020ptm#CLAIM-04`, `#EQ-29`, `#EQ-31`, `Ai:2025quf#EQ-05`, `#EQ-09`, `#EQ-10`, `#EQ-12`, `#CLAIM-02` — QCD-to-chiral-EFT matching of the 't Hooft vertex and large-$N_c$ auxiliary Lagrangian (selecting $\xi = \theta$ vs $-\bar\alpha$), proportionality of $m_{\eta'}^2$ to the subvolume susceptibility, kinetic-term derivation from QCD, and one-loop neutron EDM conclusions (`Ai:2025quf#CLAIM-02`).
- `Ai:2020ptm#DEF-06` — Chern–Simons functional and rephased wave functional on gauge fields. *(The functional-derivative operators and domains behind `#EQ-33`, `#EQ-34` and `#CLAIM-07` also remain here. `T001-38` covers only their algebra.)*
- *(Also deferred: path-integral factorization behind `#EQ-08`, `#EQ-09`, `#EQ-11`, `#EQ-14`, `#EQ-15` and `#EQ-17`; continuum Dirac operator domains, gauge-background continuation, mode expansions, continuum spectrum and pole prescription behind `#EQ-21`, `#EQ-23`, `#EQ-25`, `#EQ-26`, `#EQ-27` and `#EQ-36`; semiclassical WKB/path-integral prefactor behind `#EQ-32` and $\theta$ superselection in `#CLAIM-06`; and the physical conclusions of `#CLAIM-01`, `#CLAIM-02`, `#CLAIM-03` and `#CLAIM-05` for QCD.)*

### 3E. Explicit BPST Fields and Zero Modes (audit proposal of 2026-12-22, seeded in Wave 17)
- **Claims:** `Ai:2020ptm#EQ-20`, `#EQ-22`, `Ai:2024cnp#EQ-03`
- **Proposed open-outcome formalization:** For the explicit rational fields of `CPlimits.tex` L500–510 and L593–629, compute the field strength and its duality, apply the Dirac operator to the printed zero mode, and evaluate the zero-mode norm and the charge integral over $\mathbb{R}^4$ with the stated conventions.
- **Route out of Tier 3:** Split into separate tasks for the 't Hooft symbol algebra and pointwise duality, the zero-mode equation, and the two radial integrals. The regulated propagator, the spectrum of nonzero modes and the single-zero-mode property stay deferred.

---

## Unformalized Assumptions & Validity Limits (Reference)

Across the five papers (checked 2026-12-28), **15 `ASSUMP-*`** (`Ai:2020ptm`: 5, `Ai:2022htq`: 1, `Ai:2024cnp`: 5, `Ai:2024vfa`: 2, `Ai:2025quf`: 2) and **17 `LIMIT-*`** (`Ai:2020ptm`: 3, `Ai:2022htq`: 3, `Ai:2024cnp`: 6, `Ai:2024vfa`: 3, `Ai:2025quf`: 2) entries remain `extracted` without Lean references. Under LeanHEP's protocol (`AGENTS.md` §1.6), assumptions and validity limits are never proved as standalone theorems; instead, they are promoted to `encoded_as_hypothesis` as they are incorporated into `structure` fields or theorem hypotheses in future Tier 1 / Tier 2 tasks.

Four definitions are also `extracted`: `Ai:2020ptm#DEF-01` and `Ai:2024cnp#DEF-01` without Lean references, and `Ai:2024cnp#DEF-02` and `#DEF-03` with links to a rotor analogue only (`T001-153`). These counts will grow when `T001-178`–`T001-181` extract the missing sections.
