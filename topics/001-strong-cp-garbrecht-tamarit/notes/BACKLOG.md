# Formalization Backlog — Topic 001 (`001-strong-cp-garbrecht-tamarit`)

This document permanently records the triage of all unformalized `claim`, `equation`, and `definition` entries extracted into `literature/*/claims.yaml` after the completion of Wave 1–3 tasks (`T001-01`–`T001-33`, `F001-17`).

It is stored under `notes/` so it is never overwritten when `./leanhep-cli report` regenerates `REPORT.md`.

---

## Tier 1 — Seeded (`T001-34`–`T001-40`)

Directly formalizable algebraic, analytic, and operator-theoretic targets seeded as open-outcome extension tasks:

| Task | Claim IDs | Scope |
| :--- | :--- | :--- |
| [`T001-34`](../tasks/T001-34.yaml) | `Ai:2025quf#EQ-04`, `#EQ-05`, `#EQ-09`, `#EQ-10`, `#ASSUMP-03` | $U(1)_A$ spurion invariance classification of $\xi(\theta, \bar\alpha)$ and basis-rotation consistency. |
| [`T001-35`](../tasks/T001-35.yaml) | `Ai:2025quf#EQ-07`, `#EQ-08`, `#CLAIM-01`, `#CLAIM-02` | Exact $2\times 2$ chiral field-redefinition algebra for $c_1$, $c_2$, $c_3$ nucleon–pion couplings. |
| [`T001-36`](../tasks/T001-36.yaml) | `Ai:2024cnp#EQ-10`, `#ASSUMP-05` | Classification of multiplicative sector weights $f : \mathbb{Z} \to \mathbb{C}$ with and without $|f| = 1$. |
| [`T001-37`](../tasks/T001-37.yaml) | `Ai:2022htq#EQ-02`, `Ai:2024cnp#EQ-14` | Fourier generating-function classification of parity-even subvolume-convolution solutions vs modified-Bessel uniqueness. |
| [`T001-38`](../tasks/T001-38.yaml) | `Ai:2024vfa#EQ-08`, `#EQ-10`, `#EQ-12`–`#EQ-14`, `Ai:2024cnp#EQ-16` | Abstract momentum-shift unitary conjugation, covariant gauge-derivative equivalence, and Bloch winding transformation. |
| [`T001-39`](../tasks/T001-39.yaml) | `Ai:2024vfa#CLAIM-03` | Kernel preservation under commuting evolution $[H, Q_i] = 0$ and counterexample with nonzero surface term $S$. |
| [`T001-40`](../tasks/T001-40.yaml) | `Ai:2024cnp#CLAIM-05` | Rotor lifted-displacement winding cosets $\phi_f - \phi_i + 2\pi\mathbb{Z}$ vs unconstrained open-boundary flux. |

---

## Tier 2 — Pending (Formalizable with Moderate Toy-Model Abstraction)

These items are strong candidates for a future wave once Tier 1 completes, requiring an explicit finite-dimensional or countable-mode toy model:

### 2A. Subvolume Exterior Removal & Local Phase Assignment
- **Claims:** `Ai:2024cnp#EQ-08`, `Ai:2024cnp#EQ-09`, `Ai:2024cnp#EQ-12`, `Ai:2024cnp#EQ-13`, `Ai:2025quf#EQ-11`
- **Proposed open-outcome formalization:** Unify the exterior-volume limit ($\Omega_2 \to \infty$) cancellation of $I_{\Delta n - \Delta n_1}(2\kappa\Omega_2)(-1)^{N_f(\Delta n - \Delta n_1)} e^{i\alpha(\Delta n - \Delta n_1)}$ with `T001-28` (`ChargeCutoff`), determining exact conditions on the cutoff scheme and phase $\theta + \alpha$ under which the local subvolume expectation reduces to the $\theta$-independent local weights $(-1)^{-N_f k} e^{-i\bar\alpha k}$.

### 2B. Local vs Global Topological Susceptibility Under Reversed Limit Orders
- **Claims:** `Ai:2024cnp#DEF-02`, `Ai:2024cnp#DEF-03`, `Ai:2024cnp#CLAIM-03`
- **Proposed open-outcome formalization:** Building on `T001-16`, `T001-24`, and `T001-32`, formulate a clean toy model contrasting $\chi_{\mathrm{loc}}$ (vacuum correlator formed before integrating) against $\chi_{\mathrm{glob}}$ (double volume integral divided by $\Omega$) under both limit orders, and classify when $\chi_{\mathrm{loc}} \neq \chi_{\mathrm{glob}}$.

### 2C. Spectral Expansion & Large-Euclidean-Time Vacuum Projection
- **Claims:** `Ai:2022htq#EQ-04`, `Ai:2022htq#EQ-05`, `Ai:2022htq#EQ-06`
- **Proposed open-outcome formalization:** For a countable energy spectrum $(E_n)_{n \ge 0}$ with ground-state energy $E_0$ and endpoint overlaps $a_n, b_n$, formalize the exact hypotheses (strict gap $E_n > E_0$, nonzero vacuum overlap $a_0 b_0 \neq 0$, and summability/dominated convergence) under which $e^{E_0 T} \sum_n a_n b_n e^{-E_n T} \to a_0 b_0$ as $T \to \infty$, and exhibit counterexamples when gap or uniform summability fails.

### 2D. Hermiticity & Common Gauge Phase on the Configuration Slice
- **Claims:** `Ai:2024vfa#EQ-11`, `Ai:2024vfa#CLAIM-02`, `Ai:2024cnp#CLAIM-06`, `Ai:2024cnp#CLAIM-07`
- **Proposed open-outcome formalization:** Test the authors' Hermiticity argument for a state-independent gauge phase $\theta^{(i)} = \theta^{(j)}$ in a finite-dimensional / discrete-lattice Hilbert space model with a unitary winding shift $U$ and self-adjoint Hamiltonian $H$, identifying what domain or irreducibility hypotheses are actually required (high potential for uncovering hidden assumptions).

---

## Tier 3 — Deferred / Continuum QFT & Path-Integral Prose

These extracted items belong to infinite-dimensional continuum QFT, 4D path integrals, or non-Abelian principal-bundle geometry and are **not** direct Lean 4 formalization targets unless narrowed to a specific finite-dimensional counterexample (as done in `T001-29`):

### 3A. Dilute Instanton Gas & Fermion Propagator Expansions (`Ai:2024cnp`)
- `Ai:2024cnp#DEF-01` — Instanton/anti-instanton count constraint $n - \bar n = \Delta n$.
- `Ai:2024cnp#EQ-03`, `#EQ-04`, `#EQ-05`, `#EQ-06`, `#CLAIM-02` — Single-instanton and dilute-gas Dirac zero-mode propagators, free massive propagator away from instanton centers, and 1-flavour dilute-gas Bessel weight.

### 3B. Continuum 4D Yang–Mills Path Integrals & Open-Boundary Prescriptions
- `Ai:2022htq#CLAIM-01`, `#EQ-07`, `#CLAIM-02` — Large-$T$ path-integral prescription with open boundary conditions and matching of the effective 't Hooft vertex phase $\xi$.
- `Ai:2024cnp#EQ-01`, `#EQ-02` — Formal continuum infinite-volume-first vs finite-volume pure-gauge-boundary path-integral definitions.
- `Ai:2024cnp#CLAIM-04`, `#EQ-17`, `#EQ-18`, `#EQ-19` — Open-boundary Yang–Mills surface data, smeared Gauss generator with surface term, formal gauge-invariant projector integral over $\omega$, and Yang–Mills path integral from the unrestricted projector.

### 3C. 4D Torus ($T^4$) Bundle Geometry & Functional-Integral Inner Products (`Ai:2024vfa`)
- `Ai:2024vfa#DEF-03`, `#DEF-04`, `#DEF-05`, `#EQ-07` — Transition functions on opposite $T^4$ faces, temporal transition winding $\nu(U; S)$, 3D Chern–Simons functional $W[A]$, and $\frac{1}{16\pi^2}\int_{T^4} F\tilde F \in \mathbb{Z}$. *(Concrete finite-dimensional checks of the Chern–Simons shift and periodic face cancellation were already formalized in `T001-29`.)*
- `Ai:2024vfa#EQ-09`, `#EQ-15`, `#EQ-16` — Functional-integral inner product restricted to the gauge slice, temporal-gauge Gauss law $(D\cdot E)^a\Psi = 0$, and smeared Gauss generator with surface flux.

---

## Unformalized Assumptions & Validity Limits (Reference)

In addition to the items above, **23 `ASSUMP-*`** and **19 `LIMIT-*`** entries remain `extracted` without Lean references. Under LeanHEP's protocol (`AGENTS.md` §1.6), assumptions and validity limits are never proved as standalone theorems; instead, they are promoted to `encoded_as_hypothesis` as they are incorporated into `structure` fields or theorem hypotheses in future Tier 1 / Tier 2 tasks.
