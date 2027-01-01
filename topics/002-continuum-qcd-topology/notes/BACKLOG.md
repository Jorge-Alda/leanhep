# Formalization Backlog — Topic 002 (`002-continuum-qcd-topology`)

This document permanently records the triage of formalization gaps from completed waves and unformalized `extracted` entries in `literature/*/claims.yaml` for Topic 002.

It is stored under `notes/` so it is never overwritten when `./leanhep-cli report` regenerates `REPORT.md`.

---

## Completed Waves 1–4 Summary (`T002-01`–`T002-31`)

- **Wave 1 (`T002-01`–`T002-12`):** All 12 opening tasks certified (`R002-01`–`R002-12`).
- **Waves 2–3 (`T002-13`–`T002-25`):** Certified: `T002-13`, `T002-15`–`T002-18`, `T002-20` (via `F002-20`), `T002-21`, `T002-22`, `T002-25` (via `F-F002-25`). Merged (`pending_review`): `T002-14`, `T002-19`, `T002-23`. Open: `T002-24`.
- **Wave 4 (`T002-26`–`T002-31`):** All 6 tasks certified (`R-F002-26`, `R-F002-27`, `R002-28`, `R002-29`, `R002-30`, `R002-31`).

---

## Tier 1 — Newly Seeded Wave 5 Analytic Target (`T002-32`)

Directly formalizable single-question analytic target (following `skills/topic-admin/SKILL.md` §3):

| Task | Source / Claim IDs | Single Focused Question | Depends on |
| :--- | :--- | :--- | :--- |
| [`T002-32`](../tasks/T002-32.yaml) | `T002-26` / `T002-27` gap; `Aguado:2005kp#EQ-12`, `#EQ-13`, `#CLAIM-06` | Upgrade `T002-26`'s 2D lattice susceptibility decomposition and clipped-cell annulus bound to 4D ($a^4$/$a^8$ unscaled contact weight, `#EQ-12`, `#EQ-13`) and combine with `T002-27`'s 4D annulus integral to formalize the two scenarios of `#CLAIM-06`. | `T002-26`, `T002-27` |

---

## Tier 2 — Newly Seeded Wave 5 Correlated-Charge Model (`T002-33`)

Formalizable with an explicit finite-dimensional transfer-matrix toy model:

| Task | Source / Claim IDs | Single Focused Question | Depends on |
| :--- | :--- | :--- | :--- |
| [`T002-33`](../tasks/T002-33.yaml) | `T002-31` / `R002-31` gap | Extend `T002-31`'s 1-dependent edge-sum chain to a genuine non-factorizing $2 \times 2$ positive transfer matrix $T(\theta) = \begin{pmatrix} a e^{i\theta} & b \\ b & a e^{-i\theta} \end{pmatrix}$ ($a, b > 0$) on a periodic ring of length $n$, determining its exact real zero set and asymptotic zero-free radius as $n \to \infty$. | `T002-31` |

---

## Tier 3 — Deferred / Continuum QFT & Nonperturbative Lattice-Limit Prose

- **2D $O(3)$ / $CP^{N-1}$ nonperturbative dynamics (`Aguado:2005kp#DEF-03`–`#DEF-05`, `#EQ-05`, `#EQ-06`, `#CLAIM-02`, `#CLAIM-04`, `#CLAIM-05`, `#CLAIM-07`):** Full continuum limit existence of 2D $O(3)$ and $CP^{N-1}$ nonlinear sigma models, perturbative beta-function scaling $a(\beta) \sim \beta e^{-2\pi\beta}$, Berg–Lüscher geometric charge continuum renormalization, and whether $\beta_{\mathrm{crt}} = \infty$ or finite in 2D $O(3)$.
- **4D continuum Yang–Mills / QCD renormalization (`Aguado:2005kp#DEF-07`, `#DEF-08`, `#EQ-12`, `#EQ-13`):** Continuum existence and multiplicative renormalization of the 4D topological charge density $q(x) = \frac{1}{32\pi^2} \epsilon_{\mu\nu\rho\sigma} \mathrm{tr}(F_{\mu\nu} F_{\rho\sigma})$ beyond the finite Wilson regulator.
