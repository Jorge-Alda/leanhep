# Formalization Backlog — Topic 001 (`001-strong-cp-garbrecht-tamarit`)

This document permanently records the triage of all unformalized `claim`, `equation`, and `definition` entries extracted into `literature/*/claims.yaml` after the completion of Wave 1–3 tasks (`T001-01`–`T001-33`, `F001-17`).

It is stored under `notes/` so it is never overwritten when `./leanhep-cli report` regenerates `REPORT.md`.

---

## Tier 1 — Completed / Submitted (`T001-34`–`T001-64`, `T001-69`–`T001-74`) & Newly Seeded (`T001-79`–`T001-81`)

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
| [`T001-72`](../tasks/T001-72.yaml) / [`F001-72`](../tasks/F001-72.yaml) | `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03` | Degenerate half-shift ($s \in \mathbb{Z}+\tfrac{1}{2}$) full-sum zero vs symmetric-window contrast, integer-twist joint $(N, \beta)$ scaling, sub-cubic half-integer slow scaling, and fixed-cutoff $t = 1/3$ contrast *(fix `F001-72` merged, `R-F001-72` open; remaining gaps moved to `1K`)*. |
| [`T001-73`](../tasks/T001-73.yaml) | `Ai:2024cnp#EQ-10`, `#ASSUMP-05` | Real-charge cluster cancellation (positive finite tests, continuity-at-0 characterization, discontinuous Hamel counterexample) and coupled $\ell^1(\mathbb{Z})$ classification *(completed; certified by `R001-73`; remaining gaps moved to `1L`)*. |
| [`T001-74`](../tasks/T001-74.yaml) | `Ai:2022htq#EQ-02`, `#EQ-03`, `#LIMIT-03` | General-phase $\theta \in (-\pi, \pi]$ ray rate $\Phi(y) - (1+\cos\theta)y$, $\pi/3$ tail-cancellation blowup subsequence, and exact $O(1)$ constant `constantStar` at $\theta = \pi$ *(completed; certified by `R001-74`; remaining gaps moved to `1M`)*. |

### Newly Seeded Tier 1 Formalization Gaps (Wave 8 — `T001-79`–`T001-81`)

#### 1K. Joint $(N, \beta)$ Scaling at Non-Integer Twists Beyond Sub-Cubic & Constant Cutoffs ([`T001-79`](../tasks/T001-79.yaml)) *(gap from `T001-72` / `R001-72` / `F001-72`)*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03`
- **Proposed open-outcome formalization:** Close the exact scope gaps flagged in `R001-72` and `F001-72`: (i) at half-integer twist $t = 1/2, s = 0$, determine the behavior of $\chi_{\mathrm{glob}}(N(\beta), \beta)$ and $\chi_{\mathrm{loc}}([a, b], N(\beta), \beta)$ beyond the sub-cubic condition $(N^3 + 1)/\beta \to 0$ (testing the gap $N/\sqrt{\beta} \to 0$ with $N^3/\beta \not\to 0$, intermediate rays $N/\sqrt{\beta} \to \lambda > 0$, and fast cutoffs $N/\sqrt{\beta} \to \infty$); and (ii) for unbounded growing cutoff sequences $N(\beta) \to \infty$ at non-integer twists (odd-denominator rational $t = p/q$, even-denominator rational, and irrational $t$), determine where joint limits exist, diverge, or oscillate across residue classes of $N(\beta) \bmod q$.

#### 1L. Measurability & Local-Boundedness Regularity for Real-Charge Cluster Cancellation ([`T001-80`](../tasks/T001-80.yaml)) *(gap from `T001-73` / `R001-73`)*
- **Claims (`partially_proved`):** `Ai:2024cnp#EQ-10`, `Ai:2024cnp#ASSUMP-05`
- **Proposed open-outcome formalization:** Address the explicit future work flagged in `R001-73`: (i) test whether Lebesgue measurability (via Steinhaus's theorem) or local boundedness on an interval / positive-measure set already forces a real-charge cluster-cancellable weight $f : \mathbb{R} \to \mathbb{C}$ (with $|f| = 1$ or general $f \neq 0$) to be continuous and hence exponential $c_0 e^{\lambda q}$ (upgrading `T001-73`'s continuity-at-$0$ hypothesis); and (ii) construct an explicit coupled $\ell^1(\mathbb{Z})$ distinct-exterior ratio equality witness with non-finitely-supported local and exterior weights.

#### 1M. Complex Partition Zeros, Supercritical Tail Cancellation & Transition Scaling for Finite Bessel Sums at $\theta \notin \pi\mathbb{Z}$ ([`T001-81`](../tasks/T001-81.yaml)) *(gap from `T001-74` / `R001-74`)*
- **Claims (`partially_proved` / `extended`):** `Ai:2022htq#EQ-02`, `#EQ-03`, `#LIMIT-03`
- **Proposed open-outcome formalization:** Extend `T001-74` beyond the relative-convergence threshold and single $\theta = \pi/3$ subsequence: (i) for general $\theta \in (-\pi, \pi] \setminus \{\pi\}$ (especially obtuse angles $\cos\theta < 0$ and $\theta = \pi/2$), determine whether the complex finite Bessel sum $Z_M(\theta, x) = \sum_{|n|\le M} e^{i n \theta} I_n(x)$ has exact zeros in $x > 0$ or stays strictly nonzero for all $x > 0$, and classify the supercritical ray limit of the right insertion along $x = y M$ when tail phases do not cancel vs cancel periodically; and (ii) establish an explicit two-sided numerical enclosure (upper and lower bounds) on `T001-74`'s `constantStar` at $\theta = \pi$.

---

## Tier 2 — Completed / Submitted (`T001-56`–`T001-59`, `T001-65`–`T001-68`, `T001-75`–`T001-78`) & Newly Seeded (`T001-82`–`T001-85`)

Formalizable with explicit finite-dimensional, separable-Hilbert, or discrete-lattice toy models:

### Completed & Submitted Tier 2 Tasks

#### 2A. Subvolume Exterior Removal & Local Phase Assignment ([`T001-56`](../tasks/T001-56.yaml) / [`F001-56`](../tasks/F001-56.yaml)) — *completed via `F001-56`; certified by `R-F001-56`*
- **Claims (`partially_proved`):** `Ai:2024cnp#EQ-08`, `Ai:2024cnp#EQ-09`, `Ai:2024cnp#EQ-12`, `Ai:2024cnp#EQ-13`, `Ai:2025quf#EQ-11`
- **Scope:** Unified the exterior-volume limit ($\Omega_2 \to \infty$) cancellation of $I_{\Delta n - \Delta n_1}(2\kappa\Omega_2)(-1)^{N_f(\Delta n - \Delta n_1)} e^{i\alpha(\Delta n - \Delta n_1)}$ with `T001-28` (`ChargeCutoff`), establishing conditional ratio limits, first-moment shifts on cancelling windows, and single-pair $(\delta_1, \delta_0)$ odd-root nonexistence. Followed up by `T001-61`, `T001-62`, and `T001-71`.

#### 2B. Local vs Global Topological Susceptibility Under Reversed Limit Orders ([`T001-57`](../tasks/T001-57.yaml)) — *completed; certified by `R001-57`*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `Ai:2024cnp#DEF-03`, `Ai:2024cnp#CLAIM-03`
- **Scope:** Quantum-rotor model comparing fixed-window $\chi_{\mathrm{loc}}$ against $\chi_{\mathrm{glob}}$ under both limit orders, including exceptional-locus asymptotics and window-length dependence. Followed up by `T001-63`, `T001-68`, `T001-72`, `T001-78`, `1K`, and `2P`.

#### 2C. Spectral Expansion & Large-Euclidean-Time Vacuum Projection ([`T001-58`](../tasks/T001-58.yaml)) — *completed; certified by `R001-58`*
- **Claims (`extracted` / `partially_proved`):** `Ai:2022htq#EQ-04`, `Ai:2022htq#EQ-05`, `Ai:2022htq#EQ-06`
- **Scope:** Countable-spectrum dominated-convergence vacuum projection, uniform-gap exponential bound, degeneracy/vanishing-gap/non-summability/threshold counterexamples, and finite-dimensional unitary boundary-summed vs fixed-boundary contrast. Followed up by `T001-65`, `T001-75`, and `2M`.

#### 2D. Hermiticity & Common Gauge Phase on the Configuration Slice ([`T001-59`](../tasks/T001-59.yaml)) — *completed; certified by `R001-59`*
- **Claims (`extracted`):** `Ai:2024vfa#EQ-11`, `Ai:2024vfa#CLAIM-02`, `Ai:2024cnp#CLAIM-06`, `Ai:2024cnp#CLAIM-07`
- **Scope:** Discrete inner-product-space analysis showing cross-sector vanishing without self-adjointness, a $\mathbb{C}^2$ counterexample where Hermiticity and $[H, U] = 0$ do not force a common Bloch angle, a connected-Hamiltonian-graph sufficient condition, and a degenerate-energy superposition witness. Followed up by `T001-66`, `T001-67`, `T001-76`, `T001-77`, `2N`, and `2O`.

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
- **Scope:** Separable `HilbertBasis` bounded-operator insertion ratios (rank-one ground projection vs degenerate ground spaces and vanishing boundary overlaps) and continuous-spectrum threshold ratios (`AtEdge`, `weighted_threshold_ac`, `threshold_ratio`). Remaining gaps moved to `2M`.

#### 2J. Unitary $U(2)$ Boundary Conditions & Circle Wave-Packet Orthogonality ([`T001-76`](../tasks/T001-76.yaml)) — *completed; certified by `R001-76`*
- **Claims (`extracted`):** `Ai:2024vfa#CLAIM-02`, `Ai:2024vfa#EQ-11`, `Ai:2024cnp#CLAIM-06`
- **Scope:** Green-adjoint classification of maximal boundary conditions for $-d^2/dx^2$ on $[0, L]$, single-valued self-adjoint Hilbert graph construction without Sobolev trace identification, $L^2([0, L])$ Bloch eigenbasis completeness, and circle Parseval smeared orthogonality. Remaining gaps moved to `2N`.

#### 2K. Tight-Binding Winding Lattice: Parity, Sector Energies & Two Angles ([`T001-77`](../tasks/T001-77.yaml) / [`F001-77`](../tasks/F001-77.yaml)) — *fix `F001-77` merged (`R-F001-77` open)*
- **Claims (`partially_proved` / `extracted`):** `Ai:2024cnp#CLAIM-07`, `Ai:2024vfa#CLAIM-02`
- **Scope:** Concrete nearest-neighbour Peierls-phase hopping model `hopL` and twisted translation `transL` on $\mathbb{Z} \to \mathbb{C}$ and finite rings $\mathbb{Z}/M\mathbb{Z}$, proving constrained dispersion $E = \varepsilon - 2t\cos(\gamma - a)$, definite parity iff $\gamma - a \in \pi\mathbb{Z}$, and independent commuting-operator angle locking vs decoupling. Remaining gaps moved to `2O`.

#### 2L. Periodic Winding Model with Exact Charge Constraint ([`T001-78`](../tasks/T001-78.yaml) / [`F001-78`](../tasks/F001-78.yaml)) — *fix `F001-78` merged (`R-F001-78` open)*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03`
- **Scope:** Circular lattice of $L$ sites with uniform single-step compensated charge configurations obeying $\sum_{t,t'} F_k(t, t') = k^2$ within each sector, demonstrating that without a local transfer matrix the local amplitude $B$ can still vary independently of $m$. Remaining gaps moved to `2P`.

### Newly Seeded Tier 2 Formalization Gaps (Wave 8 — `T001-82`–`T001-85`)

#### 2M. Multi-Time Two-Point Correlator Projection & Unbounded Polynomial-Growth Observables ([`T001-82`](../tasks/T001-82.yaml)) *(gap from `T001-75` / `R001-75`)*
- **Claims (`partially_proved`):** `Ai:2022htq#EQ-04`, `#EQ-05`, `#EQ-06`, `Ai:2022htq#ASSUMP-03`
- **Proposed open-outcome formalization:** Extend `T001-75`'s single-time bounded-operator insertion ratio on a separable `HilbertBasis ℕ ℂ H` to (i) two-point Euclidean-time correlator ratios $\frac{\langle \phi_f | e^{-H(T/2 - \tau)} \mathcal{O}_1 e^{-H\tau} \mathcal{O}_2 e^{-HT/2} | \phi_i \rangle}{\langle \phi_f | e^{-HT} | \phi_i \rangle}$ as $T \to \infty$ at fixed $\tau > 0$ (testing convergence to $\langle 0 | \mathcal{O}_1 e^{-(H - E_0)\tau} \mathcal{O}_2 | 0 \rangle$ and classifying degeneracy / vanishing-overlap failure), and (ii) unbounded energy-polynomially bounded observables $\mathcal{O}$ (e.g. diagonal or band-limited operators with $\| \mathcal{O} e_n \| \le C (1 + |E_n|^p)$) where $e^{-HT/2} \mathcal{O} e^{-HT/2}$ remains bounded for $T > 0$.

#### 2N. Sobolev $H^2([0, L])$ Domain Identification & Periodic-Operator Bloch–Floquet Decomposition ([`T001-83`](../tasks/T001-83.yaml)) *(gap from `T001-76` / `R001-76`)*
- **Claims (`extracted`):** `Ai:2024vfa#CLAIM-02`, `Ai:2024vfa#EQ-11`, `Ai:2024cnp#CLAIM-06`
- **Proposed open-outcome formalization:** Address the explicit domain gap noted in `T001-76` by (i) identifying the self-adjoint Bloch extension domain of $-d^2/dx^2$ on $[0, L]$ with the $H^2$ Fourier-series characterization ($\sum_n (1 + (2\pi n + \theta)^4) |c_n|^2 < \infty$) and proving boundary-trace regularity and continuity of $\psi, \psi'$ on $[0, L]$ from the Fourier domain; and (ii) formalizing the unitary Bloch–Floquet decomposition of a periodic lattice or differential Hamiltonian $H$ into fibers $H_\theta$ over $S^1$, proving fiberwise diagonalization and direct-integral orthogonality across distinct $\theta$-fibers.

#### 2O. Parameter-Dependent Level Crossing at $\theta = \pi$ & $\ell^2(\mathbb{Z})$ Spectral Analysis for Rotor / Tight-Binding Models ([`T001-84`](../tasks/T001-84.yaml)) *(gap from `T001-77` / `R001-77` / `F001-77`)*
- **Claims (`partially_proved` / `extracted`):** `Ai:2024cnp#CLAIM-07`, `Ai:2024vfa#CLAIM-02`
- **Proposed open-outcome formalization:** Close the two gaps flagged in `R001-77` and `T001-77`: (i) construct a concrete parity-symmetric rotor or 2-band periodic-lattice Hamiltonian $H(\theta, V)$ exhibiting an exact parameter-dependent ground-state level crossing at $\theta = \pi$ as the potential/coupling $V$ varies (testing spontaneous parity breaking at $\theta = \pi$ for $V = 0$ vs gap opening and definite-parity ground state for $V \neq 0$); and (ii) formalize the nearest-neighbour hopping operator `hopL` as a genuine bounded self-adjoint operator on $\ell^2(\mathbb{Z})$ (not just algebraic functions $\mathbb{Z} \to \mathbb{C}$), determining its spectrum $[\varepsilon - 2|t|, \varepsilon + 2|t|]$ and proving absence of normalizable $\ell^2(\mathbb{Z})$ plane-wave eigenvectors.

#### 2P. Genuine Local Positive Transfer-Matrix Model with Exact Winding Sum Rule & Reflection Positivity ([`T001-85`](../tasks/T001-85.yaml)) *(gap from `T001-78` / `R001-78` / `F001-78`)*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03`
- **Proposed open-outcome formalization:** Close the locality gap noted in `T001-78` (which used a non-local global-compensation mixture rather than a local transfer matrix): construct a genuine **local** discrete-time positive transfer-matrix / i.i.d. local-step winding model on a circular lattice of $L$ sites (e.g. local winding increments $q_t \in \{-1, 0, +1\}$ or Villain-type local steps with factorized positive Boltzmann weight $\prod_{t=1}^L w(q_t)$ conditioned on $\sum_{t=1}^L q_t = k$), verify reflection positivity and the exact finite-volume charge sum rule $\sum_{t,t'} F_k(t, t') = k^2$, and evaluate $\chi_{\mathrm{loc}}$ vs $\chi_{\mathrm{glob}}$ under both limit orders to determine whether locality + positivity + sum rule forces $B = c$ (making $\chi_{\mathrm{glob}} \to 0$ in the volume-first order).

---

## Tier 3 — Deferred / Continuum QFT & Path-Integral Prose

These extracted items belong to infinite-dimensional continuum QFT, 4D path integrals, or non-Abelian principal-bundle geometry and are **not** direct Lean 4 formalization targets unless narrowed to a specific finite-dimensional counterexample (as done in `T001-29`):

### 3A. Dilute Instanton Gas & Fermion Propagator Expansions (`Ai:2024cnp`)
- `Ai:2024cnp#DEF-01` — Instanton/anti-instanton count constraint $n - \bar n = \Delta n$.
- `Ai:2024cnp#EQ-03`, `#EQ-04`, `#EQ-05`, `#EQ-06`, `#CLAIM-02` — Single-instanton and dilute-gas Dirac zero-mode propagators, free massive propagator away from instanton centers, and 1-flavour dilute-gas Bessel weight. *(The physical instanton derivation of `eq:Ansatz0` in `T001-55`/`T001-60`/`T001-70` and of the exterior Bessel kernel `K` in `T001-56`/`T001-61` also remain deferred here.)*

### 3B. Continuum 4D Yang–Mills Path Integrals & Open-Boundary Prescriptions
- `Ai:2022htq#CLAIM-01`, `#EQ-07`, `#CLAIM-02` — Large-$T$ path-integral prescription with open boundary conditions and matching of the effective 't Hooft vertex phase $\xi$. *(Field-eigenstate path-integral representations behind `Ai:2022htq#EQ-04`–`#EQ-06` in `T001-58`/`T001-65`/`T001-75` remain deferred here.)*
- `Ai:2024cnp#EQ-01`, `#EQ-02` — Formal continuum infinite-volume-first vs finite-volume pure-gauge-boundary path-integral definitions. *(Continuum 4D path-integral factorization in `T001-62`/`T001-71`, cluster decomposition `#ASSUMP-04` in `T001-64`/`T001-73`, and 4D Yang–Mills correlator renormalization / continuum limits in `#DEF-02`, `#DEF-03`, `#CLAIM-03` from `T001-63`/`T001-68`/`T001-72`/`T001-78` remain deferred here.)*
- `Ai:2024cnp#CLAIM-04`, `#EQ-17`, `#EQ-18`, `#EQ-19` — Open-boundary Yang–Mills surface data, smeared Gauss generator with surface term, formal gauge-invariant projector integral over $\omega$, and Yang–Mills path integral from the unrestricted projector.

### 3C. 4D Torus ($T^4$) Bundle Geometry & Functional-Integral Inner Products (`Ai:2024vfa`)
- `Ai:2024vfa#DEF-03`, `#DEF-04`, `#DEF-05`, `#EQ-07` — Transition functions on opposite $T^4$ faces, temporal transition winding $\nu(U; S)$, 3D Chern–Simons functional $W[A]$, and $\frac{1}{16\pi^2}\int_{T^4} F\tilde F \in \mathbb{Z}$. *(Concrete finite-dimensional checks of the Chern–Simons shift and periodic face cancellation were already formalized in `T001-29`.)*
- `Ai:2024vfa#EQ-09`, `#EQ-15`, `#EQ-16` — Functional-integral inner product restricted to the gauge slice, temporal-gauge Gauss law $(D\cdot E)^a\Psi = 0$, and smeared Gauss generator with surface flux. *(Finite-graph discrete IBP and boundary-vanishing kernel equivalence for `EQ-15`/`EQ-16` were partially formalized in `T001-51`; continuum functional operators, 4D gauge-orbit derivatives, physical Hamiltonian domains, gauge-fixing `#ASSUMP-06`/`#ASSUMP-07`, temporal-gauge physical inner products `#ASSUMP-08`/`#ASSUMP-09`, and non-normalizable gauge-field $\delta(\theta^{(i)} - \theta^{(j)})$ overlaps in `#EQ-11`/`#CLAIM-02`/`Ai:2024cnp#CLAIM-06`/`#CLAIM-07` from `T001-66`/`T001-67`/`T001-76`/`T001-77` remain deferred.)*

---

## Unformalized Assumptions & Validity Limits (Reference)

In addition to the items above, **18 `ASSUMP-*`** and **18 `LIMIT-*`** entries remain `extracted` without Lean references. Under LeanHEP's protocol (`AGENTS.md` §1.6), assumptions and validity limits are never proved as standalone theorems; instead, they are promoted to `encoded_as_hypothesis` as they are incorporated into `structure` fields or theorem hypotheses in future Tier 1 / Tier 2 tasks.
