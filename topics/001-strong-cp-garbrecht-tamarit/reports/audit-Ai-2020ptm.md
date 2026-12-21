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
| [`ANOM-001-13`](../anomalies/ANOM-001-13.yaml) | High | `L2351–2475` (App. A) | `Ai:2020ptm#EQ-35`, `#EQ-36` | `derivation_gap` | [Original note](../notes/ANOM-001-13.md) and [correction](#appendix-a-correction-for-anom-001-13) | For $k^2>m_I^2$ and $m_I\ne0$, the printed Gram matrix has zero diagonal and each Dirac norm is nonzero. The corrected projector formula requires a nonzero root. The rational inverse works everywhere off the pole. |
| [`ANOM-001-14`](../anomalies/ANOM-001-14.yaml) | High | `L679–695`, `L768–775` (§3.2) | `Ai:2020ptm#ASSUMP-01`, `#EQ-01` *(unextracted §3.2)* | `derivation_gap` | [ANOM-001-14.md](../notes/ANOM-001-14.md) | Euclidean complex-mass eigenvectors `eq:eigenv` have norm squared $\sqrt{1 + m_I^2/|\lambda^E|^2} > 1$ for all $m_I \neq 0$, distorting `spectralsum:complexmass` by that mode-dependent factor; `L769–774` omits the Pauli curvature term $+\frac{i}{2}\gamma_m^E\gamma_n^E F_{mn}^E$. |
| [`ANOM-001-15`](../anomalies/ANOM-001-15.yaml) | Medium | `L1630–1670` (§4.6) | `Ai:2020ptm#CLAIM-04` *(unextracted §4.6)* | `derivation_gap` | [ANOM-001-15.md](../notes/ANOM-001-15.md) | $N_f = 3$ chiral EFT prints $m_{\eta'}^2 = 8|\lambda|f_\pi^2$ instead of $12|\lambda|f_\pi^2$, omits $f_\pi^4$ in vacuum stationarity (`L1668`) and large-$|\lambda|$ condition (`L1669`), and uses unshifted `L1664` inconsistently with shifted `L1668`. |
| [`ANOM-001-16`](../anomalies/ANOM-001-16.yaml) | Low/Med | `L542`, `L1193–1224`, `L1827`, `L2240`, `L2458` | `Ai:2020ptm#EQ-10`, `#EQ-04`, `#ASSUMP-04`, `#LIMIT-02` | `missing_offset_or_regime` | [ANOM-001-16.md](../notes/ANOM-001-16.md) | Missing upper bound $n - \Delta n \le 2n$ in `EQ-10`, Minkowski Stokes-line sign-flip sensitivity in `EQ-04`, and verified local typos (`L542`, `L2240`, `L2458`). |

## Appendix A correction for ANOM-001-13

The original anomaly filing predates the extraction of EQ-35 and EQ-36. The
Jordan defect concerns the eigenvalue equation at line 2352. At the common
origin of momentum and $m_I$, the matrix is scalar. Away from that origin
on $k^2=m_I^2$, its nonzero shifted part squares to zero. The mass shell
lies strictly above $m_I^2$ only for $m_R\ne0$.

Two qualifications apply to the historical evidence note. The spatial sign
in the printed columns matches the flipped slash, but this alone does not
give eigenvectors. For $k^2>m_I^2$ the principal square roots leave only
columns 1 and 2 satisfying the flipped equation for $m_I>0$, and only 3
and 4 for $m_I<0$. The stated timelike Gram and signed norm formulas
require $m_I\ne0$. At $k^2=0$ and $m_I\ne0$ the printed formulas divide
by zero in one pair. This coordinate singularity leaves the matrix
invertible, as the [null momentum test](../../../LeanHEP/Topics/StrongCP/Audits/R_F001_94.lean)
illustrates.

### Working-copy LaTeX for CPlimits.tex, Appendix A

Use these substitutions to keep the cross-reference and introduction
consistent with the momentum-space result. Lines 947–949 already specify
the Feynman boundary condition as a separate choice.

~~~latex
% L423
that we refer to as $\vartheta$-conjugation. For the separate algebraic
problem of the free inverse see \ref{app:freeprop}.

% L884
In \ref{app:freeprop} we give the momentum-space projectors for the
free Minkowski operator with a complex mass term at distinct eigenvalues.

% L897, from "However, this is not the case" up to "Finally," (exclusive)
The Dirac form is indefinite. In the free case a nonreal eigenvalue
forces a zero Dirac norm, whereas for a real eigenvalue the adjoint
identity alone leaves this norm undetermined. The projectors in
\ref{app:freeprop} follow from the quadratic matrix identity.

% L943
is the free propagator in the trivial background. The momentum-space
inverse away from its pole is given in \ref{app:freeprop}.

% L2337
We examine the momentum-space inverse entering Eq.~\eqref{S:0inst}
away from its pole. In Minkowski spacetime the free operator is

% L2341
and we seek eigenfunctions of the form
~~~

Keep the eigenvalues at lines 2355–2358. In place of lines 2360–2459 use
the following momentum-space statement. It drops the unsupported
position-space argument, including the use of $f_j(k)$ in place of
$f_j(k')$ before the delta function in line 2446. The numerator in line
2458 needs the phase $\alpha$. A prescription at the pole requires a
separate argument.

~~~latex
Write $m_R=m\cos\alpha$, $m_I=m\sin\alpha$,
$N=\slashed k-i m_I\gamma^5$ and $M=N-m_R\mathbb I_4$.
Since $N^2=(k^2-m_I^2)\mathbb I_4$, either nonzero root
$s^2=m_I^2-k^2$ gives the complementary projectors
\[
 P_\pm=\tfrac12(\mathbb I_4\mp iN/s),\qquad
 M=(-m_R-is)P_-+(-m_R+is)P_+ .
\]
For $k^2\ne m^2$ we have
\[
 M^{-1}=\frac{\slashed k+m e^{-i\alpha\gamma^5}}{k^2-m^2}.
\]
When also $s\ne0$, this equals
$P_-/(-m_R-is)+P_+/(-m_R+is)$.
~~~

Replace the zero-norm argument at lines 2461–2475 with the following
finite-dimensional implication. It applies to genuine eigenvectors.

~~~latex
For real momentum and real $m_R,m_I$, $M^\dagger\gamma^0=\gamma^0 M$.
If $M u_j=\xi_j u_j$, then
$(\xi_j-\xi_i^*)u_i^\dagger\gamma^0 u_j=0$.
This forces a vanishing diagonal product for a nonreal eigenvalue.
For a real eigenvalue the diagonal identity gives no such constraint.
~~~

R-F001-94 correction by @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max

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
