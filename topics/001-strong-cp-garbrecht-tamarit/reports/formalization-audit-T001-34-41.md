# Formalization audit of seven Strong CP extensions

15 December 2026 · [Snapshot 7f5b6b2](https://github.com/Jorge-Alda/leanhep/tree/7f5b6b23b22401ba4c007170d1f1d72634ee0bb5) · @Jorge-Alda · GPT-6.3-Astra · medium

All seven reviews are certified. The remaining work concerns the passage from mathematical models to source claims. The most consequential gap is the inference from a conserved charge to an eigenbasis in T001-39/41. The most accessible new theorem is a sharper version of the equal-mass result in T001-35.

| Task | Established in Lean | First remaining step | Source coverage |
|---|---|---|---|
| [34](#t001-34) | Exact real covariance and determinant phases | Recover a continuous real lift or work modulo $2\pi$ | EQ-04 extended, EQ-05/09/10 partial |
| [35](#t001-35) | Chiral pair identities and conditional first-order coefficients | Remove the redundant equal-mass restriction, then derive the variation | EQ-07/08 extended, CLAIM-01/02 partial |
| [36](#t001-36) | Complete classification on $\mathbb Z$ | Derive the normalized law from an explicit independence condition | EQ-10 partial |
| [38](#t001-38) | Derivation conjugation and discrete winding | Construct a representation satisfying the two sets of assumptions together | EQ-08/10/12/13/14 and EQ-16 partial |
| [39](#t001-39) | Joint-kernel inclusion and a boundary obstruction | Identify the physical kernel and derive commutation | CLAIM-03 partial |
| [40](#t001-40) | Fixed rotor endpoints and an independent additive flux | Realize a varying flux by histories with fixed endpoints | CLAIM-05 partial |
| [41](#t001-41) | Joint-kernel equality for bounded evolution | Separate invariance from an eigenbasis and extend beyond bounded operators | CLAIM-03 partial, missing reference |

**Reading guide.** The links below locate the existing proofs and the pinned source records. Calculations under “Next” or “Test” are proposed mathematical work, not new Lean declarations. An assumption can be legitimate even when the paper requires a separate argument for it.

## T001-34

[Determinant phases](../../../LeanHEP/Topics/StrongCP/Extensions/T001_34.lean#L95) · [Ai:2025quf](../literature/Ai_2025quf/claims.yaml#L264) · clearingcomment.tex L179–190, 225–249

Let $\theta$ be the initial angle, $\alpha$ the mass determinant phase, $N_f$ the flavour count and $\beta$ the rotation parameter. A shift $t=2N_f\beta$ acts by $(\theta,\alpha)\mapsto(\theta+t,\alpha-t)$. For $N_f\ne0$, exact real covariance of $\xi$ is equivalent to $\xi=-\alpha+h(\theta+\alpha)$ for an arbitrary real function $h$. Both $\theta$ and $-\alpha$ qualify. At $N_f=0$ every shift is trivial. The [matrix converse](../../../LeanHEP/Topics/StrongCP/Extensions/T001_34.lean#L261) requires a nonzero determinant and gives equality modulo $2\pi$ only. Singular matrices give no phase information. A zero prefactor likewise removes the constraint from a weighted interaction.

**Next.** For a fixed orbit define
$$
r(t)=\xi(\theta+t,\alpha-t)-\xi(\theta,\alpha)-t.
$$
Assume the exponential law along the whole orbit. Then $r(t)\in2\pi\mathbb Z$. Continuity along the orbit and $r(0)=0$ give the exact law by [T001-40’s constancy lemma](../../../LeanHEP/Topics/StrongCP/Extensions/T001_40.lean#L119). Without continuity, $\xi=\theta+2\pi\lfloor\theta\rfloor$ passes the exponential test and fails the exact one. A global phase on the torus still requires periodic compatibility. Also distinguish invariance of the individual complex term from invariance of its real sum with its conjugate.

**Physical input.** Choosing a prescription requires a matching observable and the relation between its phase and $\xi$ at L249. The CP conclusions at L190 require an action on fields and observables. [T001-25](../../../LeanHEP/Topics/StrongCP/Extensions/T001_25.lean#L58) already computes the printed auxiliary-term sign change and completes the square. Reconcile that convention before identifying it with the determinant expansion. Do not count the sign check as outstanding.

## T001-35

[Pair transformation](../../../LeanHEP/Topics/StrongCP/Extensions/T001_35.lean#L105) · [Ai:2025quf](../literature/Ai_2025quf/claims.yaml#L395) · clearingcomment.tex L203–218

Given unitary $u$ and $U=u^2$, the two mass structures have equal scalar and opposite pseudoscalar parts. The third structure becomes the identity pair, hence has zero off-diagonal entries. The transformation rule is defined on flavour pairs. The [first-order definitions](../../../LeanHEP/Topics/StrongCP/Extensions/T001_35.lean#L181) and Sylvester solution do not construct a differentiable square-root branch. Hermiticity of the pion perturbation is used to combine opposite entries.

**Next, an exact strengthening.** In this file $\beta=\bar\theta$. Write $p=(\beta+\varphi_1+\varphi_2)/2$, $d=(\varphi_1-\varphi_2)/4$ for the two vacuum angles $\varphi_j$. With masses $m_j$, [Kang_re](../../../LeanHEP/Topics/StrongCP/Extensions/T001_35.lean#L311) gives, for $\cos d\ne0$,
$$
\operatorname{Re}K=-\frac{m_1\sin(p+d)+m_2\sin(p-d)}{2\cos d}
=-\frac{(m_1+m_2)\sin p+(m_1-m_2)\cos p\tan d}{2}.
$$
Thus for $m_1=m_2=m$ the coefficient is $-m\sin p$ without stationarity, positivity or $\cos p\ne0$. To write $p=(\beta+\xi)/2$ use $\varphi_1+\varphi_2=\xi$. The existing [equal-mass proof](../../../LeanHEP/Topics/StrongCP/Extensions/T001_35.lean#L355) uses stronger assumptions to show the angles agree. That intermediate conclusion can fail at $\cos p=0$ while the coefficient formula survives. Test $\beta=\pi$, $\xi=0$, $\varphi_1=-\varphi_2=\pi/4$. Equal masses satisfy the stationarity relation with unequal angles and $\operatorname{Re}K=-m$.

**Genuine boundary.** Set $a=e^{i\varphi_1/2}$ and $b=e^{i\varphi_2/2}$. The diagonal Sylvester divisors $2a,2b$ cannot vanish here. The off-diagonal divisor $a+b$ vanishes for $\varphi_1-\varphi_2=2\pi+4\pi k$, $k\in\mathbb Z$. The equation $(a+b)X_{12}=D_{12}$ then has no solution for nonzero right side and infinitely many otherwise. Lean's division by zero selects zero. Even the removable equal-mass scalar limit cannot justify that matrix derivative. Prove differentiability on a chosen nonsingular branch and classify solvability on its boundary.

**Further work.** Derive the pair rule using chiral projectors and the adjoint. Control the L206 approximation on a selected vacuum branch before replacing it by exact equality. [T001-17](../../../LeanHEP/Topics/StrongCP/Extensions/T001_17.lean#L210) covers alignment and [specific Dashen minima](../../../LeanHEP/Topics/StrongCP/Extensions/T001_17.lean#L371). [smallAngle_coefficient](../../../LeanHEP/Topics/StrongCP/Extensions/T001_35.lean#L437) is a polynomial identity under linearized stationarity, with no error estimate. A one-loop neutron electric dipole statement requires the remaining transformed interactions, the observable and a field-redefinition argument beyond the vanishing vertex.

## T001-36

[Integer weights](../../../LeanHEP/Topics/StrongCP/Extensions/T001_36.lean#L225) · [Ai:2024cnp](../literature/Ai_2024cnp/claims.yaml#L544) · cpconservation.tex L606–613

Multiplicativity allows zero or $f(n)=z^n$ with $z\ne0$. The real-angle conclusion needs unit modulus, equivalent for a nonzero multiplicative weight to boundedness on all integers. One unit value at a nonzero index suffices. [The counterexample](../../../LeanHEP/Topics/StrongCP/Extensions/T001_36.lean#L322) $2^n$ defeats normalization at zero alone. The identically zero function is distinct from $0^n$, which fails at $(1,-1)$. The unrestricted implication in L611 cannot be proved as printed for real $\theta$.

**Next.** Give ASSUMP-04 a precise finite version. For finitely supported weights $a,b$ and an observable $O$ on the first integer index, study independence from $b$ of
$$
R=\frac{\sum_{n,m} f(n+m)a_n b_m O_n}{\sum_{n,m} f(n+m)a_n b_m}
$$
where the denominator is nonzero. If independence holds for **all** such tests, select two rows, let $O$ select one row, and compare two single-column choices of $b$. Choose row weights avoiding both zero denominators. A zero column already gives a zero minor. Cross multiplication forces all two-by-two minors of $f(n+m)$ to vanish. In particular $f(0)f(n+m)=f(n)f(m)$ and $f(n)^2=f(0)f(2n)$. A nonzero family therefore has $f(0)\ne0$ and $f/f(0)$ is multiplicative. The constant $f=i$ shows why normalization matters even with unit modulus.

The physical argument still needs to justify the test family, the integer approximation at the boundary, convergence and cancellation for the chosen volume and cutoff limits, and a reason for ASSUMP-05. [T001-30](../../../LeanHEP/Topics/StrongCP/Extensions/T001_30.lean#L86) treats preservation of convolution under twists. [T001-42](../../../LeanHEP/Topics/StrongCP/Extensions/T001_42.lean#L111) assumes a phase-factorized model. Neither yields cluster independence.

## T001-38

[Conjugation](../../../LeanHEP/Topics/StrongCP/Extensions/T001_38.lean#L78) · [Ai:2024vfa EQ-08 through EQ-14, selected equations](../literature/Ai_2024vfa/claims.yaml#L481) · torus.tex L314–321, 379–386, 479–492, 542–545, 571–574 · [Ai:2024cnp EQ-16](../literature/Ai_2024cnp/claims.yaml#L1171), reply_to_recents.tex L120–123

For a derivation $D$ of a commutative complex algebra and an element $W$, assume a unit $E$ satisfies $DE=ic(DW)E$. Conjugation of $P_\kappa=-iD-\kappa DW$ by $E^{-1}(\cdot)E$ gives $P_{\kappa-c}$. Necessity of $c=\kappa$ uses $DW\ne0$, scalar cancellation and all test vectors. If $DW=0$ the shift disappears for every $c$. The [formal series model](../../../LeanHEP/Topics/StrongCP/Extensions/T001_38.lean#L177) witnesses invertibility. It supplies no Hilbert norm or unitary operator.

Independently, [bloch_iff](../../../LeanHEP/Topics/StrongCP/Extensions/T001_38.lean#L213) takes a permutation $U$ with $W(Ua)=W(a)+1$. For any real $\theta$, the multiplier $e^{in\theta}$ for all signed windings is equivalent to invariance of $e^{-i\theta W}\Psi$. The increment precludes finite orbits. [T001-29](../../../LeanHEP/Topics/StrongCP/Extensions/T001_29.lean#L652) computes the corrected periodic shift under matching fluxes, and [its counterexample](../../../LeanHEP/Topics/StrongCP/Extensions/T001_29.lean#L724) warns against mixing conventions. Neither constructs the required degree-one action here.

**Next.** First compose the conjugation twice to cover the kinetic square, keeping the derivative acting on the multiplier. Then realize both results on one space of functions with real $W$, a measure, invariant domains and a consistent transformation law. For EQ-08/12 derive the functional derivative at L481 and the momentum–electric-field identification. For EQ-16 prove a smeared commutator with the correct normalization. For EQ-13/14 construct the projected gauge derivatives and prove one vanishing condition. [The present equivalence](../../../LeanHEP/Topics/StrongCP/Extensions/T001_38.lean#L139) transports vanishing between bases without establishing it in either.

## T001-39

[Algebraic invariance](../../../LeanHEP/Topics/StrongCP/Extensions/T001_39.lean#L32) · [Ai:2024vfa CLAIM-03](../literature/Ai_2024vfa/claims.yaml#L826) · torus.tex L615–620

For linear maps $Q_j$ commuting with $H$, the intersection $K=\bigcap_j\ker Q_j$ is preserved by $H$, polynomials in $H$, and any separately supplied commuting evolution. This gives inclusion. For $Q=G-S$ and $[H,Q]=0$, [bulk_kernel_invariant_iff](../../../LeanHEP/Topics/StrongCP/Extensions/T001_39.lean#L58) gives the precise extra condition $SHv=HSv$ for every $v\in\ker G$. When $S=0$ it is automatic. The [swap example](../../../LeanHEP/Topics/StrongCP/Extensions/T001_39.lean#L70) has a nonzero charge kernel yet fails bulk preservation. An empty family or a trivial kernel makes invariance uninformative.

**Next.** Introduce smeared bulk and surface maps indexed by admissible gauge parameters. Derive their decomposition using the divergence identity, integration by parts and LIMIT-05. Identify the joint kernel with the physical Gauss-law space, including the converse from all smearings to the local constraint. Derive charge commutation for the constructed generator. The bounded exponential step is already covered by T001-41.

## T001-40

[Endpoint classification](../../../LeanHEP/Topics/StrongCP/Extensions/T001_40.lean#L91) · [Ai:2024cnp CLAIM-05](../literature/Ai_2024cnp/claims.yaml#L1124) · reply_to_recents.tex L159

For $t_i<t_f$ the allowed real displacements of continuous lifts are exactly $\varphi_f-\varphi_i+2\pi\mathbb Z$. Two continuous lifts of the same circle path differ by a constant period. The derivative integral result assumes a globally $C^1$ lift. At equal times incompatible endpoints give the empty set and compatible ones give only zero. When times are reversed the ordered interval used for continuity is empty. General path lifting and a relative homotopy classification remain possible extensions beyond the stated endpoint result.

[FluxWindings](../../../LeanHEP/Topics/StrongCP/Extensions/T001_40.lean#L206) quantifies over an independent real $\Phi$. Taking $\Phi=w-d$ for one allowed displacement $d$ realizes any $w$. A fixed flux merely translates the discrete set. For the field-theory claim one needs two admissible histories with identical endpoints whose normalized charges differ by a noninteger. Surjectivity onto all reals is stronger than necessary.

**Next, an explicit test.** On the unit four-cube oriented by $dt\wedge dx\wedge dy\wedge dz$, take an Abelian potential
$$
A=f(t)\,dx+g(t)y\,dz,\qquad f=t(1-t),\qquad g=ctf,\quad c\in\mathbb R.
$$
Both endpoint pullbacks vanish. Since $dA=f'\,dt\wedge dx+g'y\,dt\wedge dz+g\,dy\wedge dz$,
$$
\int dA\wedge dA=2\int_0^1 f'g\,dt
=c\int_0^1 t(f^2)'\,dt=-c/30.
$$
This is an unnormalized calculation. The lateral face $y=1$ contributes, and the potential is nonperiodic in $y$ for $c\ne0$. Formalize the polynomial example, then specify the embedding into one commuting Lie-algebra direction, trace normalization and admissible lateral data before comparing two values of $c$. Check ASSUMP-07/09 and LIMIT-08 separately. This example does not settle a periodic or fixed-boundary formulation.

## T001-41

[Bounded evolution](../../../LeanHEP/Topics/StrongCP/Extensions/T001_41.lean#L32) · [Ai:2024vfa CLAIM-03](../literature/Ai_2024vfa/claims.yaml#L826) · torus.tex L615–620

On a complex Banach space, bounded $H,Q_j$ with $[H,Q_j]=0$ give $U(t)=\exp(-itH)$ and $U(t)K=K$. Commutation gives inclusion at both times and $U(-t)$ supplies the preimage. This closes the bounded evolution step of T001-39. Unitarity would need extra structure. For example $H=iI$ gives $U(t)=e^tI$. The first commutation lemma alone has no completeness hypothesis. The inverse and image equality use completeness.

**Registry correction.** CLAIM-03 currently references T001-39 only. Add the [commutation](../../../LeanHEP/Topics/StrongCP/Extensions/T001_41.lean#L32), [inverse](../../../LeanHEP/Topics/StrongCP/Extensions/T001_41.lean#L39) and [image equality](../../../LeanHEP/Topics/StrongCP/Extensions/T001_41.lean#L47) declarations and update the notes. Keep the claim partial. The [provenance record](../../../LeanHEP/Topics/StrongCP/Extensions/T001_41.lean#L62) already identifies CLAIM-03.

**Test the eigenbasis assertion at L620 separately.** On $L^2([0,1])$ let $H$ multiply by $x$ and $Q$ by the indicator of $[1/2,1]$. Both are bounded self-adjoint and commute. The kernel consists of functions supported in the lower half up to null sets. An eigenvector of $H$ would have to be supported on a singleton, hence is zero in $L^2$. Thus even a nonzero invariant kernel need not have an eigenbasis under these assumptions. This tests the general inference, without determining the spectrum of the paper's Hamiltonian.

**Next.** Prove the eigenbasis statement with finite-dimensional self-adjoint hypotheses or add a suitable pure-point spectral assumption. For unbounded generators, formulate invariance via commuting spectral projections or an explicit domain and resolvent argument. A commutator on test functions alone does not supply these hypotheses. Establish domain preservation and the boundary conditions from T001-39 separately.

## Suggested order of work

1. Correct the missing T001-41 registry references. This is bookkeeping, with no change to the claim status.
2. Prove the T001-35 equal-mass simplification and the T001-34 continuous-lift implication using existing lemmas. Both have explicit hypotheses and short tests.
3. Formalize the T001-36 finite independence criterion, the T001-40 cube example and the T001-41 eigenbasis counterexample as independent results. They isolate three different missing assumptions.
4. Pursue the physical matching, loop analysis and common operator representation only with explicit source inputs and boundary conditions.

## Audit checks

The task packets were generated with `./leanhep-cli audit prepare T001-NN` for the seven IDs. Each target was completed and its corresponding R review certified. Pinned source excerpts were checked with the literature CLI. Independent blind calculations tested the phase, mass, weight, spectral and flux arguments. The CLI rational-angle grid for $1/(1+w)$ located the antipodal singularity $w=-1$, with $w=b/a$ for the Sylvester divisor. The check of $w^N/w^N$ for $N=1,\ldots,12$ found no zeros on the unit circle. These probes test algebraic denominators only. No finite-cutoff convergence claim follows.

A fresh Lean import and kernel axiom check covered all 101 named theorems and lemmas in the seven extension files, respectively 24, 23, 23, 11, 5, 12 and 3. Only `propext`, `Classical.choice` and `Quot.sound` appeared. The CLI declaration parser shortened three dotted T001-34 names to the same prefix. The check used their full names, ending in `sub_invariant`, `at_real_mass` and `at_rotated_mass`. This was a targeted check of existing compiled modules. The new calculations in this report have not been kernel-checked.
