# Formalization Backlog — Topic 002 (`002-continuum-qcd-topology`)

This document permanently records the triage of formalization gaps from completed waves and unformalized `extracted` entries in `literature/*/claims.yaml` for Topic 002.

It is stored under `notes/` so it is never overwritten when `./leanhep-cli report` regenerates `REPORT.md`.

---

## Completed Waves 1–3 Summary (`T002-01`–`T002-25`)

- **Wave 1 (`T002-01`–`T002-12`):** All 12 opening tasks certified (`R002-01`–`R002-12`).
- **Waves 2–3 (`T002-13`–`T002-25`):**
  - Certified: `T002-13`, `T002-15`, `T002-16`, `T002-17`, `T002-18`, `T002-21`, `T002-22`.
  - Merged (`pending_review`): `T002-14`, `T002-19`, `T002-20`, `T002-23`.
  - Needs fix / Open: `T002-24` (open), `T002-25` (`needs_fix` from `R002-25` on `Aguado:2005kp#EQ-03`/`#EQ-07` lattice-spacing powers; `F002-25` open).

---

## Tier 1 — Newly Seeded Wave 4 Analytic & Lattice-Charge Targets (`T002-26`–`T002-29`)

Directly formalizable single-question algebraic, analytic, and finite-regulator targets (following `skills/topic-admin/SKILL.md` §3):

| Task | Source / Claim IDs | Single Focused Question | Depends on |
| :--- | :--- | :--- | :--- |
| [`T002-26`](../tasks/T002-26.yaml) | `T002-25` / `R002-25`; `Aguado:2005kp#EQ-03`, `#EQ-04`, `#EQ-07`, `#EQ-08`, `#CLAIM-01` | Formalize the 2D lattice susceptibility contact-vs-separated decomposition and test the clipped-cell annulus bound (including the factor-of-2 mechanism under uniform convergence and sign hypotheses). | `T002-25` |
| [`T002-27`](../tasks/T002-27.yaml) | `T002-25`; `Aguado:2005kp#EQ-02`, `#EQ-09`–`#EQ-11`, `#EQ-14`, `#CLAIM-03`, `#CLAIM-06` | Evaluate the exact 2D and 4D continuum annulus integrals $\int_{\epsilon \le |x| \le \Lambda} F_0(x)\,d^d x$ as $\epsilon \to 0^+$ for power-law $|x|^{-2d}$ and log-softened $|x|^{-2d} (\ln(1/(\mu|x|)))^{-\gamma}$ correlators. | `T002-25` |
| [`T002-28`](../tasks/T002-28.yaml) | `T002-15` / `T002-16` gap | Test whether excising a non-admissible locus from `YM.QCD.Lat.Grid n` (or a disconnected gauge-orbit subspace) permits non-constant continuous integer-valued charges whose zero-extension yields nontrivial finite response under `T002-16`. | `T002-15`, `T002-16` |
| [`T002-29`](../tasks/T002-29.yaml) | `T002-16` / `R002-16` gap | Extend `T002-16`'s unit-observable finite response formulas for bounded measurable charges to an arbitrary bounded measurable local observable $O$ on `YM.QCD.Lat.Grid n`, expressing first and second $\theta$-derivatives at $0$ via connected cumulants. | `T002-16` |

---

## Tier 2 — Newly Seeded Wave 4 Finite-Regulator & Correlated-Charge Models (`T002-30`–`T002-31`)

Formalizable with explicit finite-regulator determinant bounds or finite-range correlated toy models:

| Task | Source / Claim IDs | Single Focused Question | Depends on |
| :--- | :--- | :--- | :--- |
| [`T002-30`](../tasks/T002-30.yaml) | `T002-21` / `R002-21` gap | Determine an explicit positivity threshold on six pairwise-distinct bare masses $m_1, \dots, m_6 > 0$ guaranteeing strictly positive single-flavor Wilson determinants $\det D(U, m_f) > 0$ on every `U : Grid n`, hence positive six-flavor gauge weight without flavor pairing. | `T002-21` |
| [`T002-31`](../tasks/T002-31.yaml) | `T002-22` / `R002-22` gap | Extend `T002-22`'s independent-charge zero-free radius analysis to a 1D finite-range correlated transfer-matrix chain of local charges, testing whether the real zero-free radius stays uniformly bounded below or shrinks with volume $n$. | `T002-22` |

---

## Tier 3 — Deferred / Continuum QFT & Nonperturbative Lattice-Limit Prose

- **2D $O(3)$ / $CP^{N-1}$ nonperturbative dynamics (`Aguado:2005kp#DEF-03`–`#DEF-05`, `#EQ-05`, `#EQ-06`, `#CLAIM-02`, `#CLAIM-04`, `#CLAIM-05`, `#CLAIM-07`):** Full continuum limit existence of 2D $O(3)$ and $CP^{N-1}$ nonlinear sigma models, perturbative beta-function scaling $a(\beta) \sim \beta e^{-2\pi\beta}$, Berg–Lüscher geometric charge continuum renormalization, and whether $\beta_{\mathrm{crt}} = \infty$ or finite in 2D $O(3)$.
- **4D continuum Yang–Mills / QCD renormalization (`Aguado:2005kp#DEF-07`, `#DEF-08`, `#EQ-12`, `#EQ-13`):** Continuum existence and multiplicative renormalization of the 4D topological charge density $q(x) = \frac{1}{32\pi^2} \epsilon_{\mu\nu\rho\sigma} \mathrm{tr}(F_{\mu\nu} F_{\rho\sigma})$ beyond the finite Wilson regulator.
