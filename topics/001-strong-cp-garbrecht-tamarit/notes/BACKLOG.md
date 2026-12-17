# Formalization Backlog — Topic 001 (`001-strong-cp-garbrecht-tamarit`)

This document permanently records the triage of all unformalized `claim`, `equation`, and `definition` entries extracted into `literature/*/claims.yaml` after the completion of Wave 1–3 tasks (`T001-01`–`T001-33`, `F001-17`).

It is stored under `notes/` so it is never overwritten when `./leanhep-cli report` regenerates `REPORT.md`.

---

## Tier 1 — Completed / Submitted (`T001-34`–`T001-64`, `T001-69`) & Newly Seeded (`T001-70`–`T001-74`)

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
| [`T001-60`](../tasks/T001-60.yaml) | `Ai:2022htq#EQ-02`, `Ai:2024cnp#EQ-14`, `#ASSUMP-06` | Bidirectional Bessel characterization (`bessel_iff`), `WeakAnsatz` degeneracy for `exp(cΩ) I_n(2βΩ)`, and complex `twoMode` classification with `phase_form_iff` *(merged, `pending_review`; remaining gap moved to `1F`)*. |
| [`T001-61`](../tasks/T001-61.yaml) | `Ai:2024cnp#EQ-08`, `#EQ-09`, `#EQ-11`, `#EQ-12`, `#EQ-13`, `Ai:2025quf#EQ-11` | Concrete `BesselKernel.besselKernel : ChargeCutoff.Kernel` instantiation from `T001_42.besselI` discharging the abstract kernel parameter across `T001-28` and `T001-56` *(merged, `pending_review`; continuum instanton derivation remains in Tier 3A/3B)*. |
| [`T001-62`](../tasks/T001-62.yaml) | `Ai:2024cnp#EQ-12`, `#EQ-13`, `Ai:2025quf#EQ-11` | General finitely-supported local-data moment classification for `EQ-12` at odd roots of unity and vanishing local denominators *(completed; certified by `R001-62`; remaining gaps moved to `1G`)*. |
| [`T001-63`](../tasks/T001-63.yaml) | `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03` | Large-window, growing-window, and outer-cutoff $N \to \infty$ limits of rotor local/global susceptibility and unified order-of-limits contrasts *(completed; certified by `R001-63`; remaining gaps moved to `1H`)*. |
| [`T001-64`](../tasks/T001-64.yaml) | `Ai:2024cnp#EQ-10`, `#ASSUMP-05` | Nonnegative finite and $\ell^1(\mathbb{Z})$ exterior cluster-cancellation classification *(merged, `pending_review`; remaining gap moved to `1I`)*. |
| [`T001-69`](../tasks/T001-69.yaml) | `Ai:2022htq#EQ-02`, `#EQ-03`, `#LIMIT-03` | Asymptotic zero location $a_M$, ray classification along $x = \lambda M$ with uniform-in-$M$ error bounds, and $O(1)$ transition scaling for finite Bessel sums at phase $\pi$ *(promoted from `ANOM-001-10`; completed; certified by `R001-69`; remaining gap moved to `1J`)*. |

### Newly Seeded Tier 1 Formalization Gaps (Wave 7 — `T001-70`–`T001-74`)

#### 1F. Linear-in-$\Omega$ Small-Volume Ansatz & `PhaseFactorizedSectorModel` Bridge ([`T001-70`](../tasks/T001-70.yaml)) *(gap from `T001-60`)*
- **Claims (`partially_proved`):** `Ai:2022htq#EQ-01`, `Ai:2022htq#EQ-02`, `Ai:2024cnp#EQ-14`, `Ai:2024cnp#ASSUMP-06`
- **Proposed open-outcome formalization:** Relax the $\Omega^2$-parity restriction in charged sectors (which forced `WeakAnsatz` in `T001-60` to reject `exp(cΩ) I_n(2βΩ)` for `cβ ≠ 0`) to a linear-in-$\Omega$ small-volume ansatz $g_n(\Omega) = \Omega^{|n|} h_n(\Omega)$ differentiable within $[0, \infty)$ at $0$, determining whether convolution + domination bidirectionally characterizes $e^{c\Omega}\,\mathrm{twoMode}(A, B, \Omega, n)$ (including $e^{c\Omega} I_n(2\beta\Omega)$). Determine the exact symmetry, reality, and normalization conditions under which a `ComplexAnsatz` family arises from a `PhaseFactorizedSectorModel` (`Ai:2022htq#EQ-01`).

#### 1G. Higher-Order Denominator Cancellation & $\ell^1$ Local Data for `EQ-12`/`EQ-13` on `BesselKernel` ([`T001-71`](../tasks/T001-71.yaml)) *(gap from `T001-61`, `T001-62`, `R001-62`)*
- **Claims (`partially_proved`):** `Ai:2024cnp#EQ-12`, `#EQ-13`, `Ai:2025quf#EQ-11`
- **Proposed open-outcome formalization:** Using `BesselKernel.besselKernel` (`T001-61`) and its $O(x^{-2})$ fixed-index asymptotics, classify the fixed-cutoff $x \to \infty$ and diagonal iterated limits when (i) $S(\psi, N) = 0$ and the first-order corrected denominator $D(\psi, Z) = M_0(Z) + 2i\tan(\psi/2) M_1(Z) = 0$ (shown non-vacuous in `R001-62`), or (ii) $M_0(Z) = B(\psi, N, Z) = 0$ on regular windows. Separately, test extending `T001-62`'s finite-support classification to infinite-support local data $(O, Z)$ with finite first/second moments ($\sum_j (1 + |j|^r)|u_j| < \infty$), determining what tail/moment hypotheses preserve or break the $M_1(O) M_0(Z) = M_0(O) M_1(Z)$ criterion.

#### 1H. Joint $(N, \beta)$ Scaling & Degenerate Half-Shift ($s \in \mathbb{Z} + \tfrac{1}{2}$) Regimes for Rotor Susceptibilities ([`T001-72`](../tasks/T001-72.yaml)) *(gap from `T001-63`, `R001-63`)*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03`
- **Proposed open-outcome formalization:** Extend `T001-63` beyond iterated limits to (i) the joint scaling $N(\beta)/\sqrt{\beta} \to \lambda \in [0, \infty]$ of $\chi_{\mathrm{glob}}(N, \beta)$ and $\chi_{\mathrm{loc}}([a, b], N, \beta)$, determining how the transition between volume-first and sectors-first values depends on $\lambda$ and on the arithmetic type of $t$ (irrational, even-denominator rational, odd-denominator rational, half-integer); and (ii) the excluded degenerate half-shift locus $1 + e^{2\pi i s} = 0$ ($s \in \mathbb{Z} + \tfrac{1}{2}$) at half-integer twist $t \in \mathbb{Z} + \tfrac{1}{2}$, distinguishing exact partition-function zeros from genuine finite limits.

#### 1I. Cluster-Cancellation Classification for Real (Non-Integer) Charges & Coupled $\ell^1$ Weights ([`T001-73`](../tasks/T001-73.yaml)) *(gap from `T001-64`)*
- **Claims (`partially_proved`):** `Ai:2024cnp#EQ-10`, `Ai:2024cnp#ASSUMP-05`
- **Proposed open-outcome formalization:** Test cluster cancellation of topological sector weights $f : \mathbb{R} \to \mathbb{C}$ on real (non-integer) additive charges $q \in \mathbb{R}$ (modeling open-boundary fractional windings): determine whether algebraic cluster cancellation over finite or nonnegative test weights forces $f(q) = c_0 e^{\lambda q}$ or admits discontinuous Hamel-basis counterexamples without continuity/measurability, and test whether extending both local and exterior weights on $\mathbb{Z}$ to nonnegative $\ell^1(\mathbb{Z})$ sequences preserves `T001-64`'s classification.

#### 1J. General-Phase ($\theta \in (-\pi, \pi]$) Ray Classification & Exact $O(1)$ Zero Constant for Finite Bessel Sums ([`T001-74`](../tasks/T001-74.yaml)) *(gap from `T001-69`, `R001-69`)*
- **Claims (`partially_proved` / `extended`):** `Ai:2022htq#EQ-02`, `#EQ-03`, `#LIMIT-03`
- **Proposed open-outcome formalization:** Extend `T001-69`'s phase-$\pi$ ray classification of $\sum_{|n|\le M} e^{i n \theta} I_n(x)$ and its right insertion along $x = \lambda M$ to general phases $\theta \in (-\pi, \pi]$: determine the critical slope $\lambda_*(\theta)$ across $\cos\theta < 0$, $\cos\theta = 0$, and $\cos\theta > 0$ separating convergence to the infinite-sum value from cutoff-dominated behavior (and whether complex partition zeros occur for $\theta \neq \pi$), and determine the exact asymptotic $O(1)$ constant $\lim_{M\to\infty}(a_M - \lambda_* M - \frac{\log M}{2 c_*})$ at $\theta = \pi$.

---

## Tier 2 — Completed / Submitted (`T001-56`–`T001-59`, `T001-65`–`T001-68`) & Newly Seeded (`T001-75`–`T001-78`)

Formalizable with explicit finite-dimensional, separable-Hilbert, or discrete-lattice toy models:

### Completed & Submitted Tier 2 Tasks

#### 2A. Subvolume Exterior Removal & Local Phase Assignment ([`T001-56`](../tasks/T001-56.yaml) / [`F001-56`](../tasks/F001-56.yaml)) — *completed via `F001-56`; certified by `R-F001-56`*
- **Claims (`partially_proved`):** `Ai:2024cnp#EQ-08`, `Ai:2024cnp#EQ-09`, `Ai:2024cnp#EQ-12`, `Ai:2024cnp#EQ-13`, `Ai:2025quf#EQ-11`
- **Scope:** Unified the exterior-volume limit ($\Omega_2 \to \infty$) cancellation of $I_{\Delta n - \Delta n_1}(2\kappa\Omega_2)(-1)^{N_f(\Delta n - \Delta n_1)} e^{i\alpha(\Delta n - \Delta n_1)}$ with `T001-28` (`ChargeCutoff`), establishing conditional ratio limits, first-moment shifts on cancelling windows, and single-pair $(\delta_1, \delta_0)$ odd-root nonexistence. Followed up by `T001-61`, `T001-62`, and `1G`.

#### 2B. Local vs Global Topological Susceptibility Under Reversed Limit Orders ([`T001-57`](../tasks/T001-57.yaml)) — *completed; certified by `R001-57`*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `Ai:2024cnp#DEF-03`, `Ai:2024cnp#CLAIM-03`
- **Scope:** Quantum-rotor model comparing fixed-window $\chi_{\mathrm{loc}}$ against $\chi_{\mathrm{glob}}$ under both limit orders, including exceptional-locus asymptotics and window-length dependence. Followed up by `T001-63`, `T001-68`, `1H`, and `2L`.

#### 2C. Spectral Expansion & Large-Euclidean-Time Vacuum Projection ([`T001-58`](../tasks/T001-58.yaml)) — *completed; certified by `R001-58`*
- **Claims (`extracted` / `partially_proved`):** `Ai:2022htq#EQ-04`, `Ai:2022htq#EQ-05`, `Ai:2022htq#EQ-06`
- **Scope:** Countable-spectrum dominated-convergence vacuum projection, uniform-gap exponential bound, degeneracy/vanishing-gap/non-summability/threshold counterexamples, and finite-dimensional unitary boundary-summed vs fixed-boundary contrast. Followed up by `T001-65` and `2I`.

#### 2D. Hermiticity & Common Gauge Phase on the Configuration Slice ([`T001-59`](../tasks/T001-59.yaml)) — *completed; certified by `R001-59`*
- **Claims (`extracted`):** `Ai:2024vfa#EQ-11`, `Ai:2024vfa#CLAIM-02`, `Ai:2024cnp#CLAIM-06`, `Ai:2024cnp#CLAIM-07`
- **Scope:** Discrete inner-product-space analysis showing cross-sector vanishing without self-adjointness, a $\mathbb{C}^2$ counterexample where Hermiticity and $[H, U] = 0$ do not force a common Bloch angle, a connected-Hamiltonian-graph sufficient condition, and a degenerate-energy superposition witness. Followed up by `T001-66`, `T001-67`, `2J`, and `2K`.

#### 2E. Separable Hilbert-Space Spectral Resolution & Continuous-Spectrum Vacuum Projection ([`T001-65`](../tasks/T001-65.yaml)) — *merged, `pending_review`*
- **Claims (`partially_proved`):** `Ai:2022htq#EQ-04`, `#EQ-05`, `#EQ-06`, `Ai:2022htq#ASSUMP-03`, `#ASSUMP-05`
- **Scope:** Separable `HilbertBasis ℕ ℂ H` iterated projection without trace-class, exact unconditional 3-index summability criterion, unbounded-below failure counterexamples, and finite-Borel-measure threshold mass extraction $e^{aT}\int_{[a,\infty)} e^{-ET}\,d\mu(E) \to \mu(\{a\})$. Remaining gaps moved to `2I`.

#### 2F. 1D Bloch-Domain Symmetry & Boundary-Term Coupling Across $\theta$-Sectors ([`T001-66`](../tasks/T001-66.yaml)) — *merged, `pending_review`*
- **Claims (`extracted`):** `Ai:2024vfa#CLAIM-02`, `Ai:2024vfa#EQ-11`, `Ai:2024cnp#CLAIM-06`
- **Scope:** Integration-by-parts boundary form for $-d^2/dx^2$ on $C^2([0, L])$ Bloch domains (mutual symmetry iff $\theta_1 = \theta_2$; restricted zero-trace coexistence) and cyclic $\mathbb{Z}/M\mathbb{Z}$ orthogonality. Remaining gaps moved to `2J`.

#### 2G. Discrete Winding-Shift + Parity Algebra & Energy-Eigenstate Parity ([`T001-67`](../tasks/T001-67.yaml)) — *merged, `pending_review`*
- **Claims (`partially_proved`):** `Ai:2024cnp#CLAIM-07`
- **Scope:** Discrete $(H, U, P)$ model with $P U P = U^{-1}$ and $[H, U] = 0$: exclusion of ordinary parity outside $\pi\mathbb{Z}$, orthogonal degenerate partners at $-\theta$, exact simple-eigenline criterion at $\theta \in \pi\mathbb{Z}$, and transported parity $P_\theta$ vs ordinary parity. Remaining gaps moved to `2K`.

#### 2H. Gapped Finite-Correlation-Length Toy Model for Local vs Global Susceptibility ([`T001-68`](../tasks/T001-68.yaml)) — *merged, `pending_review`*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03`
- **Scope:** Prescribed open-interval exponential correlator $A e^{-D|\tau-\tau'|}$ with `T001-57` winding weights at $s = 0$: $\chi_{\mathrm{loc}} \to B = 2A/D$, $\chi_{\mathrm{glob}} \to B - c$ (volume-first on regular cutoffs; vanishes iff $B = c$) vs $B$ (sectors-first off half-integers), and odd-root / half-integer nonexistence/divergence. Remaining gaps moved to `2L`.

### Newly Seeded Tier 2 Formalization Gaps (Wave 7 — `T001-75`–`T001-78`)

#### 2I. Operator-Insertion Ratios & Continuous-Spectrum Threshold Ratios in Separable/Measure Hilbert Spaces ([`T001-75`](../tasks/T001-75.yaml)) *(gap from `T001-65`)*
- **Claims (`partially_proved`):** `Ai:2022htq#EQ-04`, `#EQ-05`, `#EQ-06`, `Ai:2022htq#ASSUMP-03`
- **Proposed open-outcome formalization:** Extend `T001-65` from scalar vacuum amplitudes to Euclidean-time operator-insertion ratios $\frac{\langle \phi_f | e^{-HT/2} \mathcal{O} e^{-HT/2} | \phi_i \rangle}{\langle \phi_f | e^{-HT} | \phi_i \rangle}$ as $T \to \infty$ in (i) a separable `HilbertBasis ℕ ℂ H` with bounded $\mathcal{O}$ (classifying unique vs degenerate ground states and vanishing boundary overlaps $\langle \phi_f | 0 \rangle \langle 0 | \phi_i \rangle = 0$), and (ii) a continuous-spectrum measure model $\frac{\int_{[a,\infty)} e^{-ET} f(E)\,d\mu(E)}{\int_{[a,\infty)} e^{-ET} g(E)\,d\mu(E)}$ (testing whether the ratio converges to $f(a)/g(a)$ at an absolutely continuous threshold despite both numerator and denominator decaying to $0$).

#### 2J. Adjoint-Domain Characterization of 1D Bloch Extensions & $\ell^2(\mathbb{Z})$-to-$L^2(S^1)$ Distributional $\theta$-Orthogonality ([`T001-76`](../tasks/T001-76.yaml)) *(gap from `T001-66`)*
- **Claims (`extracted`):** `Ai:2024vfa#CLAIM-02`, `Ai:2024vfa#EQ-11`, `Ai:2024cnp#CLAIM-06`
- **Proposed open-outcome formalization:** Upgrade `T001-66`'s symmetry-only boundary-form check for $H = -d^2/dx^2$ on $[0, L]$ by characterizing the adjoint domain and $U(2)$ self-adjoint extension boundary conditions (determining which extensions preserve a single Bloch phase $\theta$ vs couple opposite boundary traces, and verifying $L^2([0, L])$ completeness of the Bloch eigenbasis $e^{i(2\pi n + \theta)x/L}$), and formalize the Bloch–Floquet unitary transform $\ell^2(\mathbb{Z}) \to L^2(S^1)$ to test smeared-wavepacket orthogonality corresponding to `Ai:2024vfa#EQ-11`'s $2\pi\delta(\theta^{(i)} - \theta^{(j)})$.

#### 2K. Concrete Tight-Binding / Rotor Spectrum Under Parity & Coupled Gauge vs Translation Angles ($\theta$ vs $\theta^{\mathrm{tr}}$) ([`T001-77`](../tasks/T001-77.yaml)) *(gap from `T001-67`)*
- **Claims (`partially_proved` / `extracted`):** `Ai:2024cnp#CLAIM-07`, `Ai:2024vfa#CLAIM-02`
- **Proposed open-outcome formalization:** Instantiate `T001-67`'s abstract winding-parity algebra in (i) an explicit periodic-lattice / tight-binding rotor Hamiltonian $H$ on $\ell^2(\mathbb{Z})$ (or finite $\mathbb{Z}/M\mathbb{Z}$) with parity reflection $P\psi(n) = \psi(-n)$, determining how the energy dispersion $E(\theta)$ depends on $\theta$ and whether parity-protected level degeneracy occurs at $\theta = \pi$, and (ii) a two-unitary model with commuting gauge-winding and spatial-translation shifts $(U_{\mathrm{gauge}}, U_{\mathrm{tr}})$ to determine what algebraic/dynamical constraints force $\theta^{\mathrm{tr}} = \theta$ vs allow distinct angles.

#### 2L. Derived Transfer-Matrix Correlator with Exact Finite-Volume Charge Sum Rule & Periodic Distance ([`T001-78`](../tasks/T001-78.yaml)) *(gap from `T001-68`)*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03`
- **Proposed open-outcome formalization:** Replace `T001-68`'s hand-prescribed open-interval exponential kernel with a discrete-time periodic transfer-matrix (or circular lattice) model where the sector-conditioned two-point correlator $F_k(t, t') = \langle q_t q_{t'} \rangle_k$ is derived from a positive transfer matrix and satisfies the exact finite-volume topological charge sum rule $\sum_{t,t'} F_k(t, t') = k^2$; evaluate $\chi_{\mathrm{loc}}$ and $\chi_{\mathrm{glob}}$ under both limit orders and test whether the sum rule automatically fixes the $B = c$ cancellation condition found in `T001-68`.

---

## Tier 3 — Deferred / Continuum QFT & Path-Integral Prose

These extracted items belong to infinite-dimensional continuum QFT, 4D path integrals, or non-Abelian principal-bundle geometry and are **not** direct Lean 4 formalization targets unless narrowed to a specific finite-dimensional counterexample (as done in `T001-29`):

### 3A. Dilute Instanton Gas & Fermion Propagator Expansions (`Ai:2024cnp`)
- `Ai:2024cnp#DEF-01` — Instanton/anti-instanton count constraint $n - \bar n = \Delta n$.
- `Ai:2024cnp#EQ-03`, `#EQ-04`, `#EQ-05`, `#EQ-06`, `#CLAIM-02` — Single-instanton and dilute-gas Dirac zero-mode propagators, free massive propagator away from instanton centers, and 1-flavour dilute-gas Bessel weight. *(The physical instanton derivation of `eq:Ansatz0` in `T001-55`/`T001-60` and of the exterior Bessel kernel `K` in `T001-56`/`T001-61` also remain deferred here.)*

### 3B. Continuum 4D Yang–Mills Path Integrals & Open-Boundary Prescriptions
- `Ai:2022htq#CLAIM-01`, `#EQ-07`, `#CLAIM-02` — Large-$T$ path-integral prescription with open boundary conditions and matching of the effective 't Hooft vertex phase $\xi$. *(Field-eigenstate path-integral representations behind `Ai:2022htq#EQ-04`–`#EQ-06` in `T001-58`/`T001-65` remain deferred here.)*
- `Ai:2024cnp#EQ-01`, `#EQ-02` — Formal continuum infinite-volume-first vs finite-volume pure-gauge-boundary path-integral definitions. *(Continuum 4D path-integral factorization, cluster decomposition `#ASSUMP-04` in `T001-62`/`T001-64`, and 4D Yang–Mills correlator renormalization / reflection positivity in `#DEF-02`, `#DEF-03`, `#CLAIM-03` from `T001-63`/`T001-68` remain deferred here.)*
- `Ai:2024cnp#CLAIM-04`, `#EQ-17`, `#EQ-18`, `#EQ-19` — Open-boundary Yang–Mills surface data, smeared Gauss generator with surface term, formal gauge-invariant projector integral over $\omega$, and Yang–Mills path integral from the unrestricted projector.

### 3C. 4D Torus ($T^4$) Bundle Geometry & Functional-Integral Inner Products (`Ai:2024vfa`)
- `Ai:2024vfa#DEF-03`, `#DEF-04`, `#DEF-05`, `#EQ-07` — Transition functions on opposite $T^4$ faces, temporal transition winding $\nu(U; S)$, 3D Chern–Simons functional $W[A]$, and $\frac{1}{16\pi^2}\int_{T^4} F\tilde F \in \mathbb{Z}$. *(Concrete finite-dimensional checks of the Chern–Simons shift and periodic face cancellation were already formalized in `T001-29`.)*
- `Ai:2024vfa#EQ-09`, `#EQ-15`, `#EQ-16` — Functional-integral inner product restricted to the gauge slice, temporal-gauge Gauss law $(D\cdot E)^a\Psi = 0$, and smeared Gauss generator with surface flux. *(Finite-graph discrete IBP and boundary-vanishing kernel equivalence for `EQ-15`/`EQ-16` were partially formalized in `T001-51`; continuum functional operators, 4D gauge-orbit derivatives, physical Hamiltonian domains, gauge-fixing `#ASSUMP-06`/`#ASSUMP-07`, temporal-gauge physical inner products `#ASSUMP-08`/`#ASSUMP-09`, and distributional $\delta(\theta^{(i)} - \theta^{(j)})$ overlaps in `#EQ-11`/`#CLAIM-02`/`Ai:2024cnp#CLAIM-06`/`#CLAIM-07` from `T001-66`/`T001-67` remain deferred.)*

---

## Unformalized Assumptions & Validity Limits (Reference)

In addition to the items above, **18 `ASSUMP-*`** and **18 `LIMIT-*`** entries remain `extracted` without Lean references. Under LeanHEP's protocol (`AGENTS.md` §1.6), assumptions and validity limits are never proved as standalone theorems; instead, they are promoted to `encoded_as_hypothesis` as they are incorporated into `structure` fields or theorem hypotheses in future Tier 1 / Tier 2 tasks.
