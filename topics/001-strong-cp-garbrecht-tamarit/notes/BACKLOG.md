# Formalization Backlog — Topic 001 (`001-strong-cp-garbrecht-tamarit`)

This document permanently records the triage of all unformalized `claim`, `equation`, and `definition` entries extracted into `literature/*/claims.yaml` after the completion of Wave 1–3 tasks (`T001-01`–`T001-33`, `F001-17`).

It is stored under `notes/` so it is never overwritten when `./leanhep-cli report` regenerates `REPORT.md`.

---

## Tier 1 — Completed (`T001-34`–`T001-55`) & Newly Seeded (`T001-60`–`T001-64`)

Directly formalizable algebraic, analytic, and operator-theoretic targets:

### Completed Tier 1 Tasks

| Task | Claim IDs | Scope |
| :--- | :--- | :--- |
| [`T001-34`](../tasks/T001-34.yaml) | `Ai:2025quf#EQ-04`, `#EQ-05`, `#EQ-09`, `#EQ-10`, `#ASSUMP-03` | $U(1)_A$ spurion invariance classification of $\xi(\theta, \bar\alpha)$ and basis-rotation consistency *(completed; followed up by `T001-44`, `T001-46`)*. |
| [`T001-35`](../tasks/T001-35.yaml) | `Ai:2025quf#EQ-07`, `#EQ-08`, `#CLAIM-01`, `#CLAIM-02` | Exact $2\times 2$ chiral field-redefinition algebra for $c_1$, $c_2$, $c_3$ nucleon–pion couplings *(completed; followed up by `T001-45`, `T001-47`)*. |
| [`T001-36`](../tasks/T001-36.yaml) | `Ai:2024cnp#EQ-10`, `#ASSUMP-05` | Classification of multiplicative sector weights $f : \mathbb{Z} \to \mathbb{C}$ with and without $|f| = 1$ *(completed; followed up by `T001-48` / `F001-48`, certified by `R-F001-48`)*. |
| [`T001-37`](../tasks/T001-37.yaml) | `Ai:2022htq#EQ-02`, `Ai:2024cnp#EQ-14` | Fourier generating-function classification of parity-even subvolume-convolution solutions vs modified-Bessel uniqueness *(completed via `F001-37`; followed up by `T001-42`)*. |
| [`T001-38`](../tasks/T001-38.yaml) | `Ai:2024vfa#EQ-08`, `#EQ-10`, `#EQ-12`–`#EQ-14`, `Ai:2024cnp#EQ-16` | Abstract momentum-shift unitary conjugation, covariant gauge-derivative equivalence, and Bloch winding transformation *(completed; followed up by `T001-49`, `T001-50`)*. |
| [`T001-39`](../tasks/T001-39.yaml) | `Ai:2024vfa#CLAIM-03` | Kernel preservation under commuting evolution $[H, Q_i] = 0$ and counterexample with nonzero surface term $S$ *(completed; followed up by `T001-41`, `T001-43`, `T001-51`, `T001-53`, `T001-54`)*. |
| [`T001-40`](../tasks/T001-40.yaml) | `Ai:2024cnp#CLAIM-05` | Rotor lifted-displacement winding cosets $\phi_f - \phi_i + 2\pi\mathbb{Z}$ vs unconstrained open-boundary flux *(completed; followed up by `T001-52`)*. |
| [`T001-55`](../tasks/T001-55.yaml) | `Ai:2022htq#EQ-02`, `Ai:2024cnp#EQ-14`, `#ASSUMP-06` | Derive the pure first-harmonic generator $h(\phi) = 2\beta\cos\phi$ directly from the small-volume sector ansatz `eq:Ansatz0` and test dropping evenness in $\Omega$ at $n = 0$ *(completed; certified by `R001-55`)*. |

### Newly Seeded Tier 1 Formalization Gaps (Wave 6 — `T001-60`–`T001-64`)

#### 1A. Bessel Converse for `SmallVolumeAnsatz` & Complex First-Harmonic Generator ([`T001-60`](../tasks/T001-60.yaml)) *(gap from `T001-55`)*
- **Claims (`partially_proved`):** `Ai:2022htq#EQ-02`, `Ai:2024cnp#EQ-14`, `Ai:2024cnp#ASSUMP-06`
- **Proposed open-outcome formalization:** Determine whether the modified Bessel family $g_n(\Omega) = I_n(2\beta\Omega)$ (and $e^{c\Omega} I_n(2\beta\Omega)$ for `WeakAnsatz`) satisfies `SmallVolumeAnsatz`, right-differentiability of $f_k$ at $0$, and `SlopeDominated` (upgrading `T001-55`'s `sectors_eq_besselI_of_ansatz` to a bidirectional characterization). Extend the small-volume ansatz to complex sector weights $g : \mathbb{Z} \to \mathbb{R} \to \mathbb{C}$ to classify when the phase factor $e^{i\bar\theta\Delta n}$ of `Ai:2022htq#EQ-02` arises from complex slopes $A e^{i\phi} + B e^{-i\phi}$.

#### 1B. Concrete Modified-Bessel Instantiation of `ChargeCutoff.Kernel` ([`T001-61`](../tasks/T001-61.yaml)) *(gap from `T001-28` / `T001-56`)*
- **Claims (`partially_proved`):** `Ai:2024cnp#EQ-08`, `#EQ-09`, `#EQ-11`, `#EQ-12`, `#EQ-13`, `Ai:2025quf#EQ-11`
- **Proposed open-outcome formalization:** Construct an explicit `ChargeCutoff.Kernel` instance from `T001_42.besselI` ($I_k(x)$), verifying $I_0(x) \neq 0$, angular `HasSum` to $\exp(x\cos\theta)$, convolution $I_k(a+b) = \sum_j I_j(a) I_{k-j}(b)$, fixed-index subleading asymptotics $x(I_j(x)/I_0(x) - 1) \to -j^2/2$, and $I_0(x+b)/I_0(x+a+b) \to e^{-a}$, discharging the abstract `K : Kernel` parameter across `T001-28` and `T001-56`.

#### 1C. General Local-Data Classification for `EQ-12` at Odd Roots of Unity & Vanishing Local Denominators ([`T001-62`](../tasks/T001-62.yaml)) *(gap from `T001-56` / `R001-56` / `F001-56`)*
- **Claims (`partially_proved`):** `Ai:2024cnp#EQ-12`, `#EQ-13`, `Ai:2025quf#EQ-11`
- **Proposed open-outcome formalization:** Generalize `T001-56`'s single-pair $(\delta_1, \delta_0)$ result to arbitrary local sector data $(O_1, Z_1)$: determine the exact algebraic criterion on the local moments $M_0(\tilde O_1), M_1(\tilde O_1), M_0(\tilde Z_1), M_1(\tilde Z_1)$ separating (i) angle-independent convergence across all $\theta$ (as in `R001-56`'s $Z_1 = \delta_{-1} + 2\delta_0 + \delta_1, O_1 = \delta_0, N_f = 2$ witness), (ii) oscillation / nonexistence of the diagonal iterated limit across residue classes of $N \bmod q$ at odd rational roots of unity, and (iii) $O(x)$ divergence when the local denominator vanishes on regular exterior windows.

#### 1D. Large-Window & Outer-Cutoff Limits of Rotor Local Susceptibility ([`T001-63`](../tasks/T001-63.yaml)) *(gap from `T001-57`)*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03`
- **Proposed open-outcome formalization:** Extend `T001-57` to evaluate (i) the large-window limit $b - a \to \infty$ of the infinite-volume window integral $\lim_{\beta\to\infty} \chi_{\mathrm{loc}}([a, b])$ (classifying convergence to $c$ vs linear divergence in $b - a$ at exceptional twists), (ii) the outer cutoff limit $N \to \infty$ after $\beta \to \infty$ in the volume-first order (including odd rational roots of unity where cancelling windows recur infinitely often), and (iii) unified single-theorem order-of-limits contrasts at exceptional twists.

#### 1E. Nonnegative & Infinite-Support ($\ell^1$) Cluster-Cancellation Classification ([`T001-64`](../tasks/T001-64.yaml)) *(gap from `T001-48` / `F001-48`)*
- **Claims (`partially_proved`):** `Ai:2024cnp#EQ-10`, `Ai:2024cnp#ASSUMP-05`
- **Proposed open-outcome formalization:** Test whether `T001-48`'s `FiniteClusterCancellable` classification ($f = 0$ or $f(k) = c_0 r^k$) still holds when test weights $a, b$ are restricted to nonnegative real weights ($\mathbb{Z} \to_0 \mathbb{R}_{\ge 0}$, matching physical positive sector weights) or extended to absolutely summable $\ell^1(\mathbb{Z})$ exterior sequences (bridging `T001-48` to `T001-28`/`T001-56`), or whether weaker probe classes admit additional solutions.

---

## Tier 2 — Completed (`T001-56`–`T001-59`) & Newly Seeded (`T001-65`–`T001-68`)

Formalizable with explicit finite-dimensional or countable-mode toy models:

### Completed Tier 2 Tasks

#### 2A. Subvolume Exterior Removal & Local Phase Assignment ([`T001-56`](../tasks/T001-56.yaml) / [`F001-56`](../tasks/F001-56.yaml)) — *completed via `F001-56` (`R-F001-56` pending)*
- **Claims (`partially_proved`):** `Ai:2024cnp#EQ-08`, `Ai:2024cnp#EQ-09`, `Ai:2024cnp#EQ-12`, `Ai:2024cnp#EQ-13`, `Ai:2025quf#EQ-11`
- **Scope:** Unified the exterior-volume limit ($\Omega_2 \to \infty$) cancellation of $I_{\Delta n - \Delta n_1}(2\kappa\Omega_2)(-1)^{N_f(\Delta n - \Delta n_1)} e^{i\alpha(\Delta n - \Delta n_1)}$ with `T001-28` (`ChargeCutoff`), establishing conditional ratio limits, first-moment shifts on cancelling windows, and single-pair $(\delta_1, \delta_0)$ odd-root nonexistence. Remaining gaps moved to `1B` and `1C`.

#### 2B. Local vs Global Topological Susceptibility Under Reversed Limit Orders ([`T001-57`](../tasks/T001-57.yaml)) — *completed; certified by `R001-57`*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `Ai:2024cnp#DEF-03`, `Ai:2024cnp#CLAIM-03`
- **Scope:** Quantum-rotor model comparing fixed-window $\chi_{\mathrm{loc}}$ against $\chi_{\mathrm{glob}}$ under both limit orders, including exceptional-locus asymptotics and window-length dependence. Remaining gaps moved to `1D` and `2H`.

#### 2C. Spectral Expansion & Large-Euclidean-Time Vacuum Projection ([`T001-58`](../tasks/T001-58.yaml)) — *completed; certified by `R001-58`*
- **Claims (`extracted` / `partially_proved`):** `Ai:2022htq#EQ-04`, `Ai:2022htq#EQ-05`, `Ai:2022htq#EQ-06`
- **Scope:** Countable-spectrum dominated-convergence vacuum projection, uniform-gap exponential bound, degeneracy/vanishing-gap/non-summability/threshold counterexamples, and finite-dimensional unitary boundary-summed vs fixed-boundary contrast. Remaining gaps moved to `2E`.

#### 2D. Hermiticity & Common Gauge Phase on the Configuration Slice ([`T001-59`](../tasks/T001-59.yaml)) — *completed; certified by `R001-59`*
- **Claims (`extracted`):** `Ai:2024vfa#EQ-11`, `Ai:2024vfa#CLAIM-02`, `Ai:2024cnp#CLAIM-06`, `Ai:2024cnp#CLAIM-07`
- **Scope:** Discrete inner-product-space analysis showing cross-sector vanishing without self-adjointness, a $\mathbb{C}^2$ counterexample where Hermiticity and $[H, U] = 0$ do not force a common Bloch angle, a connected-Hamiltonian-graph sufficient condition, and a degenerate-energy superposition witness. Remaining gaps moved to `2F` and `2G`.

### Newly Seeded Tier 2 Formalization Gaps (Wave 6 — `T001-65`–`T001-68`)

#### 2E. Separable Hilbert-Space Spectral Resolution & Continuous-Spectrum Vacuum Projection ([`T001-65`](../tasks/T001-65.yaml)) *(gap from `T001-58`)*
- **Claims (`extracted` / `partially_proved`):** `Ai:2022htq#EQ-04`, `#EQ-05`, `#EQ-06`, `Ai:2022htq#ASSUMP-03`
- **Proposed open-outcome formalization:** Extend `T001-58`'s finite-dimensional unitary boundary projection (`summedBoundary_eq`) to a separable infinite-dimensional Hilbert space (`HilbertBasis ℕ ℂ H`), encoding completeness (`#ASSUMP-03`) and `#EQ-04` ($Z[T] = \langle 0 | e^{-HT} | 0 \rangle = e^{-E_0 T}$), and determining the exact Fubini / summability hypotheses required to interchange boundary sums with the spectral sum. Separately, analyze a continuous-spectrum / Stieltjes-measure model $\int_{[E_0,\infty)} e^{-ET}\,d\mu(E)$ contrasting an isolated ground-state point mass against an absolutely continuous spectral threshold.

#### 2F. 1D Bloch-Domain Self-Adjointness & Boundary-Term Coupling Across $\theta$-Sectors ([`T001-66`](../tasks/T001-66.yaml)) *(gap from `T001-59`)*
- **Claims (`extracted`):** `Ai:2024vfa#CLAIM-02`, `Ai:2024vfa#EQ-11`, `Ai:2024cnp#CLAIM-06`
- **Proposed open-outcome formalization:** Test the integration-by-parts mechanism of `Ai:2024vfa#CLAIM-02` on a 1D interval $[0, L]$ with $H = -d^2/dx^2$ on $C^2([0, L])$ functions satisfying Bloch boundary conditions $\psi(L) = e^{i\theta}\psi(0)$, $\psi'(L) = e^{i\theta}\psi'(0)$: compute the exact boundary form $\langle \phi, H\psi \rangle - \langle H\phi, \psi \rangle$ for pairs with angles $\theta_1, \theta_2$, determine when Hermiticity forces $\theta_1 = \theta_2$ vs allows vanishing boundary values, and contrast finite periodic-chain orthogonality ($\mathbb{Z}/M\mathbb{Z}$) against the distributional periodic delta $2\pi\delta(\theta^{(i)} - \theta^{(j)})$ of `Ai:2024vfa#EQ-11`.

#### 2G. Discrete Winding-Shift + Parity Algebra & Energy-Eigenstate Parity ([`T001-67`](../tasks/T001-67.yaml)) *(gap from `T001-59`)*
- **Claims (`extracted`):** `Ai:2024cnp#CLAIM-07`
- **Proposed open-outcome formalization:** Construct a discrete/rotor Hilbert-space model combining a Hamiltonian $H$, unitary winding shift $U$, and involutive parity operator $P$ obeying $P U P = U^{-1}$ and $[H, U] = 0$: determine when energy eigenstates in a fixed $\theta$-sector are $P$-eigenstates ($\theta \in \pi\mathbb{Z}$ vs generic $\theta$), compare against twisted/hidden parity $P_\theta$ and canonical momentum shifts removing $\theta$, and test degenerate-level superpositions.

#### 2H. Gapped Finite-Correlation-Length Toy Model for Local vs Global Susceptibility ([`T001-68`](../tasks/T001-68.yaml)) *(gap from `T001-57`)*
- **Claims (`extracted` / `partially_proved`):** `Ai:2024cnp#DEF-02`, `#DEF-03`, `#CLAIM-03`
- **Proposed open-outcome formalization:** Move beyond `T001-57`'s contact-plus-constant input correlator to a gapped 1D/lattice correlator model $F_k(\tau, \tau') = A e^{-\Delta|\tau-\tau'|} + S_k(\beta)$ (or a derived discrete-time rotor transfer matrix) to evaluate $\chi_{\mathrm{loc}}$ vs $\chi_{\mathrm{glob}}$ under both limit orders when the physical susceptibility arises from a finite-range smooth correlator rather than a pure contact term.

---

## Tier 3 — Deferred / Continuum QFT & Path-Integral Prose

These extracted items belong to infinite-dimensional continuum QFT, 4D path integrals, or non-Abelian principal-bundle geometry and are **not** direct Lean 4 formalization targets unless narrowed to a specific finite-dimensional counterexample (as done in `T001-29`):

### 3A. Dilute Instanton Gas & Fermion Propagator Expansions (`Ai:2024cnp`)
- `Ai:2024cnp#DEF-01` — Instanton/anti-instanton count constraint $n - \bar n = \Delta n$.
- `Ai:2024cnp#EQ-03`, `#EQ-04`, `#EQ-05`, `#EQ-06`, `#CLAIM-02` — Single-instanton and dilute-gas Dirac zero-mode propagators, free massive propagator away from instanton centers, and 1-flavour dilute-gas Bessel weight. *(The physical instanton derivation of `eq:Ansatz0` in `T001-55` and of the exterior Bessel kernel `K` in `T001-56` also remain deferred here.)*

### 3B. Continuum 4D Yang–Mills Path Integrals & Open-Boundary Prescriptions
- `Ai:2022htq#CLAIM-01`, `#EQ-07`, `#CLAIM-02` — Large-$T$ path-integral prescription with open boundary conditions and matching of the effective 't Hooft vertex phase $\xi$. *(Field-eigenstate path-integral representations behind `Ai:2022htq#EQ-04`–`#EQ-06` in `T001-58` remain deferred here.)*
- `Ai:2024cnp#EQ-01`, `#EQ-02` — Formal continuum infinite-volume-first vs finite-volume pure-gauge-boundary path-integral definitions. *(Continuum 4D path-integral factorization, cluster decomposition `#ASSUMP-04`, non-integer boundary windings in `#EQ-08`–`#EQ-14` / `Ai:2025quf#EQ-11`, and 4D correlator renormalization in `#DEF-02`, `#DEF-03`, `#CLAIM-03` remain deferred here.)*
- `Ai:2024cnp#CLAIM-04`, `#EQ-17`, `#EQ-18`, `#EQ-19` — Open-boundary Yang–Mills surface data, smeared Gauss generator with surface term, formal gauge-invariant projector integral over $\omega$, and Yang–Mills path integral from the unrestricted projector.

### 3C. 4D Torus ($T^4$) Bundle Geometry & Functional-Integral Inner Products (`Ai:2024vfa`)
- `Ai:2024vfa#DEF-03`, `#DEF-04`, `#DEF-05`, `#EQ-07` — Transition functions on opposite $T^4$ faces, temporal transition winding $\nu(U; S)$, 3D Chern–Simons functional $W[A]$, and $\frac{1}{16\pi^2}\int_{T^4} F\tilde F \in \mathbb{Z}$. *(Concrete finite-dimensional checks of the Chern–Simons shift and periodic face cancellation were already formalized in `T001-29`.)*
- `Ai:2024vfa#EQ-09`, `#EQ-15`, `#EQ-16` — Functional-integral inner product restricted to the gauge slice, temporal-gauge Gauss law $(D\cdot E)^a\Psi = 0$, and smeared Gauss generator with surface flux. *(Finite-graph discrete IBP and boundary-vanishing kernel equivalence for `EQ-15`/`EQ-16` were partially formalized in `T001-51`; continuum functional operators, gauge-fixing `#ASSUMP-06`/`#ASSUMP-07`, temporal-gauge physical inner products `#ASSUMP-08`/`#ASSUMP-09`, and distributional $\delta(\theta^{(i)} - \theta^{(j)})$ overlaps in `#EQ-11`/`#CLAIM-02`/`Ai:2024cnp#CLAIM-06`/`#CLAIM-07` remain deferred.)*

---

## Unformalized Assumptions & Validity Limits (Reference)

In addition to the items above, **18 `ASSUMP-*`** and **18 `LIMIT-*`** entries remain `extracted` without Lean references. Under LeanHEP's protocol (`AGENTS.md` §1.6), assumptions and validity limits are never proved as standalone theorems; instead, they are promoted to `encoded_as_hypothesis` as they are incorporated into `structure` fields or theorem hypotheses in future Tier 1 / Tier 2 tasks.
