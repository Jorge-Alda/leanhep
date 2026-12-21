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
| [`ANOM-001-14`](../anomalies/ANOM-001-14.yaml) | High | `L668–695`, `L768–775` (§3.2) | `Ai:2020ptm#EQ-23`, `#EQ-25` | `derivation_gap` | [Original note](../notes/ANOM-001-14.md) and [correction](#paired-modes-and-curvature-in-section-32) | For positive frequency and nonzero imaginary mass the printed squared norm exceeds one. The squared operator requires a curvature term that can annihilate individual modes. |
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

## Paired modes and curvature in Section 3.2

The [extension](../../../LeanHEP/Topics/StrongCP/Extensions/T001_95.lean)
separates the paired block of EQ-23 from the zero mode. For nonzero real
$\omega,b$ put $\lambda=i\omega$, $b=m_I$, $R=\sqrt{\omega^2+b^2}$ and
$w_\pm=\lambda\mp iR$. In the transpose pairing of the printed columns
the second component contributes $-w_\pm$. The computation in the
original ANOM-001-14 note with $+w_\pm$ therefore needs the following
correction.

$$
 v_\pm^T v_\pm=\frac{b^2/w_\pm-w_\pm}{2\lambda}=\pm\frac{R}{\omega},
 \qquad v_\pm^\dagger v_\pm=\frac{R}{|\omega|}.
$$

The block multiplier in the **second** term of the Green function
(line 694) is the squared Hermitian norm. Normalizing the columns fixes
the paired block. The full Green function also needs the separate
zero-mode term at line 693 and a justified mode expansion.

In EQ-25 the Pauli term enters with opposite signs in the two displayed
equations. It may kill a spinor even when the curvature is nonzero.
For instance, take the two-form with only $F_{14}=1$ and $F_{23}=-1$
as nonzero independent components in the paper's order. In the order
$(4,1,2,3)$, its entries $F_{01}$ and $F_{23}$ are both $-1$. The
[review witness](../../../LeanHEP/Topics/StrongCP/Audits/R_F001_95.lean)
gives the upper block $2\tau_1$ and zero lower block. Reversing the
sign of $F_{23}$ gives the [earlier witness](../../../LeanHEP/Topics/StrongCP/Audits/R001_95.lean)
with zero upper block and lower block $-2\tau_1$. These are algebraic
examples of two-forms.

### Working-copy LaTeX for CPlimits.tex

At line 542 use the following sign with the matrices at lines 478–487
and the continuation at line 540.

~~~latex
The chiral matrix is
$\gamma^5=i\gamma^0\gamma^1\gamma^2\gamma^3
=-\gamma^\E_1\gamma^\E_2\gamma^\E_3\gamma^\E_4$.
~~~

Replace lines 682–687 with the following real basis. It keeps the label
used later and avoids the singular column at $m_I=0$.

~~~latex
For $\lambda^\E=i\omega$ with $\omega>0$, set
$R=\sqrt{\omega^2+m_{\rm I}^2}$ and take $s=-1$ for
$m_{\rm I}<0$ and $s=1$ otherwise. In the orthonormal pair
$(\hat\psi^\E_\lambda,\gamma^5\hat\psi^\E_\lambda)$
the normalized spinors $\psi^\E_{\xi\pm}$ have coefficient columns
\begin{equation}\label{eq:eigenv}
 u_+=\frac{1}{\sqrt{2R}}\binom{s\sqrt{R+\omega}}{\sqrt{R-\omega}},
 \qquad
 u_-=\frac{1}{\sqrt{2R}}\binom{-s\sqrt{R-\omega}}{\sqrt{R+\omega}} .
\end{equation}
~~~

At line 690 introduce the sum conditionally. Replace lines 697–699 by
the second paragraph below.

~~~latex
Assuming completeness of the modes, one chiral zero mode for
$\eta=-1$ and $m\ne0$, the spectral expansion reads

The two real coefficient columns in Eq.~\eqref{eq:eigenv} are orthonormal
and diagonalize the normal two-dimensional block.
~~~

Replace lines 768–775 by the following equations with the same
eigenfunction and adjoint hypotheses as lines 762–766.

~~~latex
the following identities for constant real $m,\alpha$. Define
\[
 [D^\E_m,D^\E_n]=-iF^\E_{mn},\qquad
 B=\frac{i}{4}\sum_{m,n}[\gamma^\E_m,\gamma^\E_n]F^\E_{mn}.
\]
On a common domain for the products we obtain
\begin{align}
 |\xi^\E|^2\psi^\E_\xi
 &=\left(-\sum_j D^\E_j D^\E_j +m^2+B\right)\psi^\E_\xi,\\
 0&=\left(\sum_j D^\E_j D^\E_j-m^2+|\xi^\E|^2-B\right)\psi^\E_\xi .
\end{align}
~~~

At line 781 state the additional asymptotic hypothesis. Replace the
orthogonality argument starting at “As the solutions” on line 787
through the end of that line by the second passage.

~~~latex
and provided the connection and curvature terms vanish asymptotically
and derivatives have their plane-wave asymptotics, the eigenvalues satisfy

Assuming a complete continuum mode expansion with orthogonalized
degeneracies, we choose the following delta normalization
~~~

R-F001-95 correction by @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
