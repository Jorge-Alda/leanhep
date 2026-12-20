# Derivation & Precondition Audit Report — `Ai:2020ptm` (`arXiv:2001.07152v5`)

- **Paper:** W.-Y. Ai, J. S. Cruz, B. Garbrecht, C. Tamarit, *Consequences of the order of the limit of infinite spacetime volume and the sum over topological sectors for CP violation in the strong interactions* (`CPlimits.tex`, 2,482 lines)
- **Parent Task:** [`T001-90`](../tasks/T001-90.yaml) (`completed`), fixed by [`F001-90`](../tasks/F001-90.yaml) (`completed`, certified by [`R-F001-90`](../reviews/R-F001-90.yaml))
- **Extracted Claims:** [`Ai_2020ptm/claims.yaml`](../literature/Ai_2020ptm/claims.yaml)
- **Audit Methodology:**
  1. `./leanhep-cli audit prepare T001-90` and `./leanhep-cli audit lint --topic 001`
  2. Deterministic grid fuzzing (`./leanhep-cli audit fuzz`) on `EQ-04` and `EQ-13` Bessel ratios
  3. Four context-isolated **Blind Math Worker** subagents auditing anonymized mathematical chains across both extracted `T001-90` claims and unextracted sections of `CPlimits.tex` (§3.2, §4.6, §5, §6.2–6.5, Appendix A)
  4. Independent pure-stdlib Python numerical verification (Miller backward recurrence for $e^{-x} I_n(x)$ and exact $2 \times 2$ / $4 \times 4$ complex matrix arithmetic)

---

## Summary of Filed Anomaly Proposals (`ANOM-001-11` – `ANOM-001-16`)

| Anomaly ID | Priority | `CPlimits.tex` Location | Linked Claims | Kind | Evidence Note | Core Finding |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| [`ANOM-001-11`](../anomalies/ANOM-001-11.yaml) | High | `L2176–2183` (§6.4) | `Ai:2020ptm#EQ-19` | `derivation_gap` | [ANOM-001-11.md](../notes/ANOM-001-11.md) | Printed large-$\Omega$ relative fluctuation $\sqrt{\Delta m/(\kappa\Omega)}$ is false for every $\Delta m \in \mathbb{Z}$; exact Riccati ODE gives universal $1/\sqrt{2\kappa\Omega} + O((\kappa\Omega)^{-3/2})$. |
| [`ANOM-001-12`](../anomalies/ANOM-001-12.yaml) | High | `L1999–2079` (§6.2) | `Ai:2020ptm#EQ-16`, `#EQ-17`, `#LIMIT-04` | `derivation_gap` | [ANOM-001-12.md](../notes/ANOM-001-12.md) | Tail inequality `est:sum:Omega1` fails for all fixed $A>1$ and predicts decay while the true tail grows exponentially for $e < A < A_* \approx 3.01776$ (Laplace limit); denominator typo $(|\Delta n|-\overline{\Delta n_1})^2$; $C=0$ breakdown; intermediate scaling requires $\Omega_2 \gg |\Delta n|^2/\kappa$ whereas exact Neumann addition yields sharp linear $\kappa(\Omega_1+\Omega_2) \gg \max(1, |\Delta n|)$. |
| [`ANOM-001-13`](../anomalies/ANOM-001-13.yaml) | High | `L2338–2473` (App. A) | `Ai:2020ptm#EQ-01` *(unextracted App. A)* | `derivation_gap` | [ANOM-001-13.md](../notes/ANOM-001-13.md) | Free Minkowski Dirac spectral decomposition fails simultaneously on every real $k \in \mathbb{R}^4$: spatial sign flip for $\vec k \neq 0$, $\vartheta$-adjoint orthogonality/completeness breakdown for all timelike $k^2 > 0$, branch-cut flip in $k^2 > m_I^2$, $\bar f_i f_i \neq 0$ in $k^2 > m_I^2$, Jordan blocks at $k^2 = m_I^2$, and coordinate pole at $k^2 = 0$. |
| [`ANOM-001-14`](../anomalies/ANOM-001-14.yaml) | High | `L679–695`, `L768–775` (§3.2) | `Ai:2020ptm#ASSUMP-01`, `#EQ-01` *(unextracted §3.2)* | `derivation_gap` | [ANOM-001-14.md](../notes/ANOM-001-14.md) | Euclidean complex-mass eigenvectors `eq:eigenv` have norm squared $\sqrt{1 + m_I^2/|\lambda^E|^2} > 1$ for all $m_I \neq 0$, distorting `spectralsum:complexmass` by that mode-dependent factor; `L769–774` omits the Pauli curvature term $+\frac{i}{2}\gamma_m^E\gamma_n^E F_{mn}^E$. |
| [`ANOM-001-15`](../anomalies/ANOM-001-15.yaml) | Medium | `L1630–1670` (§4.6) | `Ai:2020ptm#CLAIM-04` *(unextracted §4.6)* | `derivation_gap` | [ANOM-001-15.md](../notes/ANOM-001-15.md) | $N_f = 3$ chiral EFT prints $m_{\eta'}^2 = 8|\lambda|f_\pi^2$ instead of $12|\lambda|f_\pi^2$, omits $f_\pi^4$ in vacuum stationarity (`L1668`) and large-$|\lambda|$ condition (`L1669`), and uses unshifted `L1664` inconsistently with shifted `L1668`. |
| [`ANOM-001-16`](../anomalies/ANOM-001-16.yaml) | Low/Med | `L542`, `L1193–1224`, `L1827`, `L2240`, `L2458` | `Ai:2020ptm#EQ-10`, `#EQ-04`, `#ASSUMP-04`, `#LIMIT-02` | `missing_offset_or_regime` | [ANOM-001-16.md](../notes/ANOM-001-16.md) | Missing upper bound $n - \Delta n \le 2n$ in `EQ-10`, Minkowski Stokes-line sign-flip sensitivity in `EQ-04`, and verified local typos (`L542`, `L2240`, `L2458`). |

---

## Verified-Exact Derivations in `Ai:2020ptm` (No Anomaly Filed)

To guard against false positives, the blind math workers also audited and confirmed as **algebraically exact**:
- **Section 6.4 (`L2177`, `L2181`, `L2186`, `L2218`, `L2226`):** The exact conditioned Poisson–Bessel first moment and relative variance formula (before taking the faulty asymptotic on `L2182`), the unrestricted phase-weighted averages $\langle n\rangle/\Omega = (-1)^{N_f}\kappa e^{i\bar\theta}$ and $\langle\Delta n^2\rangle/\Omega = 2\kappa(\cos(N_f\pi+\bar\theta) - 2\kappa\Omega\sin^2(N_f\pi+\bar\theta))$, and the linear-response expansion `eq:Deltan_chi` around $\theta_0 = \frac{1}{2}(1 - (-1)^{N_f})\pi$ with exact $+i$ sign.
- **Section 6.5 (`L2274–2282`):** The 3D Chern–Simons functional derivative $\delta W / \delta A^{a,i} = +\frac{g}{8\pi^2} B^{a,i}$ (with cubic coefficient $-1/6$ matching $-\frac{1}{2} f^{abc} \vec A^b \times \vec A^c$ once the `L2240` index typo is corrected) and the similarity transformation $e^{-i\theta' W}(g\frac{\delta}{i\delta\vec A}) e^{+i\theta' W} = g\frac{\delta}{i\delta\vec A} + \frac{g^2}{8\pi^2}\theta'\vec B$.
- **Appendix A (`L2357`, `L2458`):** The characteristic eigenvalues $\xi_{\{k\},i} = -m_R \mp i\sqrt{m_I^2 - k^2}$ and the closed-form algebraic inverse $M(k)^{-1} = (\slashed k + m e^{-i\alpha\gamma^5})/(k^2 - m^2)$ (aside from the missing $\alpha$ typo on `L2458`).

---

## Cross-Check Against Existing Topic 001 Anomalies & Reviews

| Existing Record | Relation to `Ai:2020ptm` | Disposition |
| :--- | :--- | :--- |
| [`ANOM-001-01`](../anomalies/ANOM-001-01.yaml), [`ANOM-001-07`](../anomalies/ANOM-001-07.yaml), [`ANOM-001-10`](../anomalies/ANOM-001-10.yaml) | Already cover odd-root phase-sum cancellation, mass-phase Wirtinger derivative, and moving $\theta = \pi$ zeros in `Ai:2022htq` / `Ai:2024cnp`. | Not re-filed; `ANOM-001-16` records only the distinct Minkowski Stokes-line sign sensitivity. |
| [`ANOM-001-03`](../anomalies/ANOM-001-03.yaml) | Covers Dashen $0/0$ discontinuity and missing-square $m_{\eta'}^2$ typo in `Ai:2025quf` ($N_f = 2$). | Distinct from `ANOM-001-15` ($N_f = 3$ coefficient $8$ vs $12$ and missing $f_\pi^4$ in `Ai:2020ptm`). |
| [`ANOM-001-06`](../anomalies/ANOM-001-06.yaml) | Already covers zero-volume idempotence $g(0) = g(0)*g(0) \not\Rightarrow \delta_{\Delta n,0}$ in `Ai:2022htq` (same gap as `Ai:2020ptm#ASSUMP-07`). | Not re-filed. |
| [`R001-90`](../reviews/R001-90.yaml) / [`F001-90`](../tasks/F001-90.yaml) / [`R-F001-90`](../reviews/R-F001-90.yaml) | Already resolved stationary-$\beta$ equality at $\phi = \pi$ in `EQ-13` and finite-$S^3$ boundary wording in `ASSUMP-03`. | Already resolved and certified. |

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: high
