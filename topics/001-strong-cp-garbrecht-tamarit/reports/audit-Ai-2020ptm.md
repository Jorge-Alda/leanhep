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
| [`ANOM-001-12`](../anomalies/ANOM-001-12.yaml) | High | `L1999–2079` (§6.2) | `Ai:2020ptm#EQ-16`, `#EQ-17`, `#LIMIT-04` | `derivation_gap` | [Original note](../notes/ANOM-001-12.md) and [correction](#moving-bessel-cutoffs-and-the-index-window) | For $x\to\infty$ and $M/x\to A>e$, the tail exceeds the printed estimate eventually. It grows for $e<A<A_*$. The plus square controls the index window. Cancellation calls for additive errors. |
| [`ANOM-001-13`](../anomalies/ANOM-001-13.yaml) | High | `L2351–2475` (App. A) | `Ai:2020ptm#EQ-35`, `#LIMIT-09`, `#EQ-36` | `derivation_gap` | [Note](../notes/ANOM-001-13.md) and [correction](#appendix-a-correction-for-anom-001-13) | The printed spinors and duals never give all the stated identities together. For $k^2>m_I^2$ and $m_I\ne0$, the printed Gram matrix has zero diagonal and each Dirac norm is nonzero. At $k^2=m_I^2$ the formulas are singular, with two size-two Jordan blocks for $(k,m_I)\ne(0,0)$, while at the common origin the operator is $-m_R I_4$. The corrected projector formula requires a nonzero root. The rational inverse works everywhere off the pole. |
| [`ANOM-001-14`](../anomalies/ANOM-001-14.yaml) | High | `L668–695`, `L768–775` (§3.2) | `Ai:2020ptm#EQ-23`, `#EQ-25` | `derivation_gap` | [Original note](../notes/ANOM-001-14.md) and [correction](#paired-modes-and-curvature-in-section-32) | For positive frequency and nonzero imaginary mass the printed squared norm exceeds one. The squared operator requires a curvature term that can annihilate individual modes. |
| [`ANOM-001-15`](../anomalies/ANOM-001-15.yaml) | Medium | `L1630–1670` (§4.6) | `Ai:2020ptm#ASSUMP-11`, `#EQ-29`, `#EQ-30`, `#CLAIM-05` | `derivation_gap` | [ANOM-001-15.md](../notes/ANOM-001-15.md) | The three-flavour singlet mass coefficient is 12. Stationarity requires the determinant factor $f_\pi^4$ and consistent phase coordinates. Local stability depends on the total Hessian, which can be positive at $\cos\delta=-1$. |
| [`ANOM-001-16`](../anomalies/ANOM-001-16.yaml) | Low/Med | `L542`, `L1193–1224`, `L1827`, `L2240`, `L2458` | `Ai:2020ptm#EQ-10`, `#EQ-04`, `#ASSUMP-04`, `#LIMIT-02` | `missing_offset_or_regime` | [Original note](../notes/ANOM-001-16.md) and [regulator correction](R001-102.md) | Missing upper bound $n - \Delta n \le 2n$ in `EQ-10`, Minkowski Stokes-line sign-flip sensitivity in `EQ-04`, and verified local typos (`L542`, `L2240`, `L2458`). |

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

> **Superseded for L2337–2475.** The current replacement for that range is
> [F001-91.tex](F001-91.tex), listed under
> [Working-copy corrections for F001-91](#working-copy-corrections-for-f001-91).
> Do not apply the entries for L2337 and L2341, the instruction to keep
> L2355–2358, or the two passages for L2360–2459 and L2461–2475 below. They
> are kept as a record. The entries for L423, L884, L897 and L943 lie
> outside that range and remain current.
>
> Both versions give the same projectors for a nonzero root and the same
> inverse for $k^2\ne m^2$. F001-91.tex is kept because it replaces the whole
> range, retains the six equation labels defined there, and writes out the
> inverse at the repeated root for $m_R\ne0$, where the formula for
> $k^2\ne m^2$ in the earlier block also applies.
>
> T001-101 reconciliation by @Jorge-Alda | model: claude-opus-5-6 | effort: high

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
- **Appendix A (`L2357`, `L2458`):** The characteristic eigenvalues $\xi_{\{k\},i} = -m_R \mp i\sqrt{m_I^2 - k^2}$ and, for $k^2\ne m^2$, the closed-form algebraic inverse $M(k)^{-1} = (\slashed k + m e^{-i\alpha\gamma^5})/(k^2 - m^2)$ (aside from the missing $\alpha$ typo on `L2458`).

---

## Working-copy corrections for F001-91

These edits refer to the original line numbers in `CPlimits.tex`, arXiv:2001.07152v5.
Keep the pinned bundle intact. [R001-91](../reviews/R001-91.yaml) concerns the
interpretation of the Hessian and repeated root. The [stability calculation](../notes/ANOM-001-15.md)
and [rank calculation](../notes/ANOM-001-13.md) give the missing hypotheses.

- **§3, L829 and L834.** The printed momentum rotation is already explicit. For the discrete modes
  $\xi_n^\vartheta=-\xi_n^{\rm E}$. The continuum uses
  $-\xi^{\rm E}(\vec k,-i e^{i\vartheta}k_0)$, as now recorded in `EQ-26`.
- **§4.6, L1641.** Keep the Lagrangian. For its three-flavour normalization use
  `$m^2_{\eta'}=12|\lambda| f_\pi^2$` at L1655 in the massless, aligned vacuum.
  In the shifted coordinates replace the contents of L1664 and L1668, respectively, with

```tex
\langle U\rangle=U_0=\operatorname{diag}_{j=u,d,s}
  \left(e^{i(\varphi_j-\alpha_j)}\right).
```

```tex
B_0 f_\pi^2 m_i\sin\varphi_i
 -2|\lambda| f_\pi^4\sin\left(\xi+\sum_j(\alpha_j-\varphi_j)\right)=0
```

At L1670 use `$|\lambda| f_\pi^2\gg B_0 m_i$` for positive $B_0 m_i$.
Stationarity alone does not determine stability. At the stationary point
$m_i=8$, $f_\pi=B_0=|\lambda|=1$, $\alpha_i=\varphi_i=0$, $\xi=\pi$,
the angle Hessian has eigenvalues $2,8,8$ even though $\cos\delta=-1$.

- **§6.5, L2284 and L2291.** For the map in L2274 use `$\alpha=\theta+\theta'$`
  and `$\delta\alpha=+\theta'$`, respectively. In L2261 the coefficient of
  $g^2\vec B/(8\pi^2)$ is $\alpha-\theta$. Conjugation by $e^{-i\theta'W}$
  adds $\theta'$ to that coefficient. Starting at $\alpha=\theta$ (L2271)
  gives L2282. The unitary map must transport the domain and observables as well.
  The inverse map shifts $\alpha$ by $-\theta'$.
  The square in L2282 hides a sign. With L2242, the operator inside
  the square is $-E'$. See [R001-101](R001-101.md) for the field in
  linear couplings, the mass phase in L1875 and the denominator
  conditions for L1906–1913 and L1949–1959.
- **Appendix A (current replacement).** This supersedes the passages for L2337–2475 in the
  [earlier Appendix A block](#working-copy-latex-for-cplimitstex-appendix-a), whose entries for
  L423, L884, L897 and L943 remain current.
  Replace L2337–2475 with [F001-91.tex](F001-91.tex),
  keeping the section heading at L2333 and the bibliography at L2478.
  It preserves the equation labels, treats the scalar origin separately and gives the
  inverse away from its pole, including a defective repeated root when $m_R\ne0$.
  The Feynman prescription is a separate boundary condition.

---

## Cross-Check Against Existing Topic 001 Anomalies & Reviews

| Existing Record | Relation to `Ai:2020ptm` | Disposition |
| :--- | :--- | :--- |
| [`ANOM-001-01`](../anomalies/ANOM-001-01.yaml), [`ANOM-001-07`](../anomalies/ANOM-001-07.yaml), [`ANOM-001-10`](../anomalies/ANOM-001-10.yaml) | Already cover odd-root phase-sum cancellation, mass-phase Wirtinger derivative, and moving $\theta = \pi$ zeros in `Ai:2022htq` / `Ai:2024cnp`. | Not re-filed; `ANOM-001-16` records only the distinct Minkowski Stokes-line sign sensitivity. |
| [`ANOM-001-03`](../anomalies/ANOM-001-03.yaml) | Covers Dashen $0/0$ discontinuity and missing-square $m_{\eta'}^2$ typo in `Ai:2025quf` ($N_f = 2$). | Distinct from `ANOM-001-15` ($N_f = 3$ coefficient $8$ vs $12$ and missing $f_\pi^4$ in `Ai:2020ptm`). |
| [`ANOM-001-06`](../anomalies/ANOM-001-06.yaml) | Already covers zero-volume idempotence $g(0) = g(0)*g(0) \not\Rightarrow \delta_{\Delta n,0}$ in `Ai:2022htq` (same gap as `Ai:2020ptm#ASSUMP-07`). | Not re-filed. |
| [`R001-90`](../reviews/R001-90.yaml) / [`F001-90`](../tasks/F001-90.yaml) / [`R-F001-90`](../reviews/R-F001-90.yaml) | Already resolved stationary-$\beta$ equality at $\phi = \pi$ in `EQ-13` and finite-$S^3$ boundary wording in `ASSUMP-03`. | Already resolved and certified. |

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: high

F001-91 correction by @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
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

The upper-right block of $\gamma^\E_4$ at lines 478–487 is $I_2$.
In the [Lean extension](../../../LeanHEP/Topics/StrongCP/Extensions/T001_97.lean),
the corresponding block of `weylGamma` is $-iI_2$. With the upper spinor
fixed, `sourceWeylE_rephase_iff` singles out $z=i$ among
$U=\operatorname{diag}(I_2,zI_2)$ by comparing $U\gamma^\E_m U^\dagger$
with the four continued matrices. This unitary preserves $\gamma^5$.
The theorem `sourceWeylE_products` gives $-\gamma^5$ in the paper’s order
$(1,2,3,4)$ and $+\gamma^5$ in order $(4,1,2,3)$.

At line 542 use the following sign with the continuation at line 540.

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

---

## Wave 10 checks against the pinned source

The edits below refer to `CPlimits.tex` in arXiv:2001.07152v5. They apply to a working copy. They leave the source excerpts, hashes and Lean statuses unchanged.

### Cubic meson term (`EQ-30`, `EQ-31`)

Use the shifted coordinates and the correction to line 1668 above. Replace
lines 1674–1678 and 1681–1686 respectively. The sign below is for the
Lagrangian at line 1641. The static potential has the opposite sign.

```latex
For $m_i,B_0,f_\pi>0$ and small $A=\xi+\sum_j\alpha_j$,
take the branch through $\varphi_i=0$ at $A=0$.
With $a=2|\lambda| f_\pi^2/B_0$
and $S=\sum_j 1/m_j$, the linearized equations give
\begin{align}\label{mphi}
 m_i\varphi_i = a\left(A-\sum_j\varphi_j\right)
 = \frac{aA}{1+aS}.
\end{align}
Only for $aS\gg1$ does the leading expression reduce to
$\widetilde m A$ with $\widetilde m=1/S$.
```

```latex
The cubic mass term is
$B_0\,\mathrm{Im}\,\mathrm{Tr}(M U_0\Phi^3)/(6f_\pi)$.
At stationarity write $C=m_i\sin\varphi_i$, common to the three flavours.
The part with one neutral isosinglet and two pions is
\begin{align}\label{EFT:CPV:mesons}
 \frac{B_0 C}{f_\pi}
 \left(\frac{\eta}{\sqrt{3}}+\sqrt{\frac{2}{3}}\,\eta^\prime\right)
 \left((\pi^0)^2+2\pi^+\pi^-\right).
\end{align}
```

The traceless pion block squares to $((\pi^0)^2+2\pi^+\pi^-)I_2$,
so there are three placements of the isosinglet factor in its cube.
The use of $\widetilde m A$ at line 1692 likewise presupposes the
small-angle and large-anomaly approximation. Matching the nucleon
operator requires a field convention and a separate low-energy constant.

### Rotated operator (`EQ-21`, `EQ-26`)

At line 819 use the lower components that multiply the upper gamma matrices in line 814.
With $c=i e^{-i\vartheta}$ the chain rule gives $\partial_4=c^{-1}\partial_0$.
This also recovers the spatial signs at line 530. Replace line 819 inside the aligned display.

```latex
 A^\vartheta_0(x^0,\vec x)
 &= i e^{-i\vartheta} A^{\mathrm E}_4(\vec x,i e^{-i\vartheta}x^0),
 & A^\vartheta_j(x^0,\vec x)
 &= A^{\mathrm E}_j(\vec x,i e^{-i\vartheta}x^0).
```

At line 822 replace the anticommutator by
`$\{\gamma^{\vartheta\mu},\gamma^{\vartheta\nu}\}=2g^{\vartheta\mu\nu}\mathsf{1}_4$`
using the normalization at line 475.

## Field convention and vanishing of the couplings (T001-104)

The following working-copy edits complete the cubic meson correction above
for `CPlimits.tex` in arXiv:2001.07152v5. In the notation of that correction,
$A=\xi+\sum_i\alpha_i$ and $a=2|\lambda| f_\pi^2/B_0$. With $B_0,f_\pi>0$,
the exact common weight at angular stationarity is
$C=m_i\sin\varphi_i=a\sin(A-\sum_i\varphi_i)$.
For positive masses put $S=\sum_i 1/m_i$ and $\delta=A-\sum_i\varphi_i$.
On a chosen real lift, `linear_error` and `constrained_error` give

$$
\left|C-\frac{aA}{1+aS}\right|
\le \frac{a}{6(1+aS)}
\left(|\delta|^3+\sum_i|\varphi_i|^3\right),\qquad
\widetilde m A-\frac{aA}{1+aS}
=\frac{\widetilde m A}{1+aS}.
$$

The registry links these EQ-29 mass derivatives and EQ-30 stationarity
results under EQ-31 because they determine the two operator coefficients.

At $A=0$ the two linear expressions agree for every $a\ge0$, including
zero. Large $aS$ controls the relative correction to the slope.
Thus one checks the sizes of the field angles and residual separately from
the large-$aS$ assumption in LIMIT-08. Imposing $\delta=0$ in the exact
finite-$a$ equation would force $C=0$.

Replace the last sentence of line 1689 and lines 1690–1694 with the following
description of the two scalar spurion contributions studied in T001-35.
Here $T(X)$ denotes the chiral rotation with left block $X^\dagger$ and right block
$X$ in the convention of T001-47.

~~~latex
Let $W$ be the diagonal unitary half-angle matrix with $W^2=U_0$.
Put $P=W\Phi W^\dagger$ and $v=\exp({\rm i}P/(2f_\pi))$, so that
$U=U_0\exp({\rm i}\Phi/f_\pi)=Wv^2W$.
Define $T(X)=P_L\otimes X^\dagger+P_R\otimes X$ and use
$N=T(W)T(v)\mathcal N$. Consider the two terms
\[
 -c_1\bar N(M^\dagger P_L+M P_R)N
 -c_2\bar N(UMU P_L+U^\dagger M^\dagger U^\dagger P_R)N.
\]
With the free parameter $c_+=2(c_1+c_2)$, their scalar term
linear in the meson fields at stationarity is
\begin{align}
\label{EFT:CPV:nucleons}
 \frac{c_+ C}{2f_\pi}\overline{\mathcal N} P \mathcal N .
\end{align}
A constant vector rephasing of the nucleons by $W^\dagger$ writes the
same bilinear with $\Phi$ in place of $P$.
~~~

The two chiral rotations matter. In the two-flavour test
`nucleon_direct_root_test`, the one-step first-order formula of T001-35
gives an off-diagonal scalar multiplier $-1/2$ before the low-energy
constants, even though the aligned imaginary parts are both one and $f_\pi=1$.
This tests a field convention without assuming a vacuum minimum.

Replace line 1696 with the following limited conclusion.

~~~latex
Take $f_\pi,B_0>0$. For positive quark masses and $\xi=\theta$,
the constrained small-angle approximation at $aS\gg1$ gives
$C\simeq\widetilde m\bar\theta$ near the aligned branch.
For nonnegative masses and $\xi+\sum_i\alpha_i\in2\pi\mathbb Z$,
every global minimum among diagonal vacua has $C=0$.
A massless flavour gives $C=0$ already at angular stationarity.
The two displayed operators then vanish. These statements alone
do not determine a neutron electric dipole moment.
~~~

For $f_\pi=B_0=m_i=1$ and $\alpha_i=0$, the examples in T001-104 show
why the qualification matters. At $\xi=0$, $|\lambda|=1/2$, the angles
$\varphi_i=\pi/2$ are stationary with $C=1$ and have higher energy than
the origin. At $\xi=\pi$, $|\lambda|=1/10$, the origin minimizes the
diagonal potential and every global diagonal minimum has $C=0$. At the same phase with
$|\lambda|=1/2$, the angles $\varphi_i=\pi/4$ minimize it and every
global diagonal minimum has $C\ne0$. The scalar nucleon coefficient can also vanish
independently when $c_+=0$.

T001-104 by @philip-soerensen-physics | model: GPT-6.3-Astra | effort: ultra

## Moving Bessel cutoffs and the index window

R001-98, @philip-soerensen-physics | model GPT-6.3-Astra | effort ultra

This corrects the interpretation of ANOM-001-12 in the project registry and
the original signed note. Write $x=\kappa\Omega_1>0$, $y=2\kappa\Omega_2>0$,
$d=\Delta n$ and $T(x,M)=\sum_{k\ge M} I_k(2x)$. Line 2022 uses an
asymptotic substitution. The strict comparison on line 2023 applies to the
surrogate series. Its geometric majorant
$R=(ex/M)^M/(\sqrt{2\pi M}(1-ex/M))$ requires $M>ex$.
For $1<A<e$ the geometric series diverges when $M/x\to A$, and the
rational expression is eventually negative. At $M=ex$ the denominator
vanishes. Lean returns zero there by convention. A limiting ratio
$A=e$ alone gives no uniform separation from this singularity.

For $x\to\infty$ and $M/x\to A>e$, T001-98 gives $T/R\to\infty$.
The exponential rate of this ratio is
$g(A)=f(A)-A(1-\log A)$, with
$f(A)=\sqrt{A^2+4}-A\operatorname{arsinh}(A/2)$.
The zero $A_*$ of $f$ lies strictly between 3 and 3.05.
The decimal 3.01776 is rounded. At $A=A_*$ the logarithmic rate of
$T$ vanishes. That statement alone leaves the limit of $T$ open.
The pointwise inequality $T<1$ holds when $M\ge A_*x$.

The R001-98 witness proves $0<g(A)<1/A$ for every $A>0$. Indeed,
$w=\exp(-\operatorname{arsinh}(A/2))$ satisfies $(A+w)w=1$.
Using $\log(Aw)\le Aw-1=-w^2$ gives
$A g(A)\le 2Aw-A^2w^2=1-w^4<1$.
Consequently $(T/R)e^{-x/A}\to0$ for $A>e$ in the limit above.
Even for the first term, $I_M(2x)\le T$ and
$1-ex/M\to1-e/A>0$, so the ratio of that term to its Stirling
surrogate grows more slowly than $e^{x/A}$.
At $x=n$, $M=3n$ the true tail grows without bound. At $M=4n$
it tends to zero. The printed estimate tends to zero in both tests.

For the individual Bessel factor, $d=M>0$ and $k=-M$ make the
minus square in L2061 vanish while the error is positive for every $y>0$.
This tests a single factor. The separate tail at L2065 still matters,
and its printed cutoff is $\overline{\Delta m_1}$.
With signed coefficients, cancellation of the leading term $C$ can
invalidate a relative estimate. For $d=0$, unit phase and weights $(1,-1)$,
shifts $(1,0)$ give a nonzero quotient asymptotic to
$-1/(4\kappa(\Omega_1+\Omega_2))$ as the total argument grows.
Shifts $(-1,1)$ give zero identically by symmetry. The exact criterion in
T001-93 concerns convergence for **every** fixed shift. Some linear combinations converge under
weaker conditions. A single shift $m=0$ gives a constant quotient.

### Working-copy LaTeX for CPlimits.tex, Section 6.2

The following replacement uses finite fixed shifts and the full integer
sums displayed in the paper. The additive quotient estimate below is
a mathematical deduction in this report. The R001-98 Lean file checks
the two slopes, the singular endpoint, the window edge and the rate gap.

Replace L2014–2027, retaining the two equation labels.

~~~latex
For fixed $z>0$ the large-order expansion gives
\begin{align}\label{eq:Inas}
 I_n(z)\sim\frac{1}{\sqrt{2\pi|n|}}
 \left(\frac{\mathrm e z}{2|n|}\right)^{|n|}
 \qquad (|n|\to\infty).
\end{align}
For a moving cutoff use $x=\kappa\Omega_1>0$, $M=\overline{\Delta n_1}$
a nonnegative integer and $s=\operatorname{arsinh}(M/(2x))$.
Weighting by $\exp(s(k-M))\ge1$ for $k\ge M$ and extending the
positive sum to all integers gives, by the generating function,
\begin{align}\label{est:sum:Omega1}
 T(x,M):=\sum_{k\ge M}I_k(2x)
 &< \exp(2x\cosh s-Ms).
\end{align}
~~~

Replace L2029–2071. This uses a common cutoff for both sums and retains
the reference to the fixed-sector expression immediately below.

~~~latex
Consider the Bessel sums over all integer sectors for finitely many
fixed shifts $m_r$ and coefficients $b_r=B_r\exp(\mathrm i\bar\alpha m_r)$.
Let $C=\sum_r b_r$, $d=\Delta n$, $y=2\kappa\Omega_2>0$ and
$M\ge\max_r |m_r|$. Divide the numerator and denominator by
$I_0(y)\exp(2x)$ and call the results $N$ and $D$.
On $|k|\le M$ use
\[
 0\le 1-\frac{I_{d-k}(y)}{I_0(y)}
 \le \frac{2(|d|+M)^2}{y}=:\delta .
\]
Indeed for $j\ge0$, positivity and monotonicity in the integer order
give $0\le I_j-I_{j+1}\le I_j-I_{j+2}=2(j+1)I_{j+1}/y$ at argument $y$.
Summing up to $j=|d-k|-1$ and using $I_{-n}=I_n$ gives the bound.
Outside this window the error is at most one. By order symmetry
the omitted mass for shift $m$ is
\[
 H_m=\exp(-2x)\big[T(x,M+1+m)+T(x,M+1-m)\big].
\]
Since $\sum_{k\in\mathbb Z} I_{k+m}(2x)=\exp(2x)$,
$0\le1-D\le\delta+H_0=:\eta$ and
$|N-C|\le\sum_r|b_r|(\delta+H_{m_r})=:E$.
Whenever $\eta<1$, the triangle inequality gives
\begin{align}\label{eq:O1Omega:cutoff}
 \left|\frac{N}{D}-C\right| &\le \frac{E+|C|\eta}{1-\eta}.
\end{align}
This remains valid for $C=0$. For fixed $x>0$, take $M\to\infty$
with $(|d|+M)^2/y\to0$. Then $\delta$ and all the tails vanish.
If $x\to\infty$ and $M/x\to A>0$, the same window condition
suffices for the normalized sums. Indeed the exponent in
Eq.~\eqref{est:sum:Omega1}, divided by $x$, tends at each shifted
cutoff to $\sqrt{A^2+4}-A\operatorname{arsinh}(A/2)<2$.
Under either set of conditions this gives the following limiting
approximation for the Bessel model.
~~~

## Three-flavour curvature and the density argument in T001-110

For the normalization of L1641 and $f_\pi>0$, the aligned singlet in the massless-quark limit has curvature
$12|\lambda| f_\pi^2$. The frozen-angle curvature in $q$ is
$C=2|\lambda| f_\pi^4$, so the conversion factor is $2N_f/f_\pi^2$
at $N_f=3$. At positive masses, $f_\pi,B_0>0$ and $C>0$, relaxation
strictly reduces the curvature. This is a local statement at alignment.
Freezing the angles is a model comparison. Identifying that curvature with
a pure-gauge observable would require a separate matching argument.

The following inputs enter the comparison with CPlimits.tex L2140–2171.

1. The dilute gas and the prescription for local charge fluctuations supply
   the finite-subvolume susceptibility. Identifying it with the result from
   a particular sector summation and controlling boundary and fixed-topology
   effects require assumptions beyond the potential.
2. The density integral uses the collective-coordinate measure, Euclidean
   Jacobian, gauge fluctuation factor, action and fermion determinant ratios.
   The continuation uses equality of the ratios and $J=iJ^{\rm E}$.
3. Replacing each $\Theta_i$ by $m_i$ requires the single discrete zero mode,
   continuum matching to the free spectrum as assumed at L2152, and an
   appropriate normalization. Factoring these masses out assumes that the
   remaining measure and gauge factors can be identified with the pure-gauge
   density. The relation $\chi^{\rm gauge}_{\Omega_1}=2\kappa^{\rm gauge}$
   is an additional gas-model input.
4. Saturating the correlator with the specified zero modes supplies the
   inverse mass factors. Reading off the vertex coefficient $\Gamma$ and
   matching it to the determinant operator require choices of normalization,
   scale and proportionality constants. Dividing by the product of masses
   requires nonzero masses or a separately justified limiting procedure.
   No statement at arbitrary colour number follows from the static calculation.

For a working copy of arXiv:2001.07152v5, replace the contents of L2162 by

```tex
|\lambda|\propto\Gamma\propto\frac{\kappa}{\prod_j m_j}
 \approx\kappa^{\rm gauge}=\frac12\chi^{\rm gauge}_{\Omega_1}\,,
```

The approximation follows the estimate at L2154. At L2165 replace the
repeated mass formula by $m_{\eta'}^2=12|\lambda| f_\pi^2$ in the massless
aligned three-flavour normalization, as at L1655.
