# Formalization audit of Wave 13 Strong CP extensions (`T001-130`–`T001-137`)

24 December 2026 · [Snapshot ed3e5fd](https://github.com/Jorge-Alda/leanhep/tree/ed3e5fd) · @Jorge-Alda · Gemini Neon · high

All eight Wave 13 tasks (`T001-130`–`T001-137`, with `T001-133` completed via fix `F001-133`) are certified, sorry-free, and axiom-clean. The most consequential paper-level finding is an intensive-vs-extensive integrality split in `T001-137`: large subvolumes make the volume-normalized log-characteristic function converge to the integer-charge gas, whereas the actual probability $\mathbb{P}(Q\in\mathbb{Z})$ decays exponentially with surface area $l^{d-1}$ in $d\ge 2$ unless boundary diluteness $\kappa w l^{d-1}\to 0$ holds. The sharpest remaining technical gaps are unequal numerator/denominator cutoffs and nonzero charge density in `T001-135`, the full 2D $(b_n-a, \pi-s_n, c_n)$ boundary layer in `T001-134`, unitary vs Wick-rotated traces in `T001-136`, and Dirichlet-mode joint scaling plus thermal winding cancellation in `T001-131`.

| Task | Established in Lean | First remaining step | Source coverage |
| :--- | :--- | :--- | :--- |
| [130](#t001-130) | Variable-tilt Bessel ratio parity split ($x\varepsilon\to\infty$ vs $x^2\varepsilon\to\infty$) and uniform $C^1$ sector pairings | Parity subclasses of individual tests ($\pi$-periodic down to $a<2$), non-periodic windows, and variable-tilt correlator ratios | `EQ-07` partial, `LIMIT-02` hypothesis, `ASSUMP-04` extracted |
| [131](#t001-131) | Joint $(N,\beta)$ periodic rotor windows, Gibbs crossings of `share`, and fixed-endpoint boundary weights | Joint $(N,\beta)$ limit for Dirichlet modes (`share(r/2)` shift), thermal winding cancellation of $-2\rho R$, and wrapping windows $L>\beta/2$ | `EQ-01` partial, `EQ-02` extended |
| [132](#t001-132) | Global minimum attainment, $E''(0)=\chi$ for $A_i,C\ge 0$, $q=\pi$ cusp criterion, and $O(1/C)$ strong-coupling rate on $|q|<\pi/8$ | Global differentiability on all $q\in\mathbb{R}$, minimizer uniqueness on $(-\pi,\pi)$, strong-coupling rate on $|q|\le\pi/2$, and $O(|q|^3)$ linearization | `EQ-29`/`EQ-30` partial, `CLAIM-04` extracted |
| [133](#t001-133) | Independent-centre count series vs sector Wirtinger derivatives, open-box leakage deficit, and volume-dependent $H(V)\to h$ | Converse $2r\beta'(r)=\beta(r)$ for single-Bessel collapse, finite-volume $Z_N=0$ poles at $\theta+\alpha=0$, and $z=0$ real-analyticity | `EQ-02`/`EQ-12`/`EQ-13` partial, `ASSUMP-02` extracted (restored by `F001-133`) |
| [134](#t001-134) | Fixed-slope limiting error along $s=\pi-k(b-a)$, general-$s$ residual-cosine threshold $c^*$, and mod-$2\pi$ uniqueness | Unconstrained 2D $(b_n-a,\pi-s_n,c_n)$ classification (including unconditional convergence at $b_n=a$), oscillatory $c(b-a)$, and $\eta'$ curvature flip | `EQ-06` extended, `LIMIT-01` hypothesis |
| [135](#t001-135) | Uniform-in-$a$ window ratio bound and exact $\max(a,M)\to\infty$ / cluster-point classification under $|d|/(a+b)\to 0$ | Unequal cutoffs $\overline{\Delta n_1}\ne\overline{\Delta m_1}$, nonzero charge density $d/(a+b)\to\gamma>0$, and explicit non-asymptotic retained bound | `EQ-17` partial, `LIMIT-04` extracted |
| [136](#t001-136) | Hermitian trace-ratio convergence criterion, Perron–Frobenius graph limit, single-power equality, and exact graph projector agreement | Unitary vs Wick-rotated `EQ-19` trace ratios, genuine non-vanishing denominator limits, spectral-gap rates, and disconnected graphs | `EQ-18`/`EQ-19` partial, `ASSUMP-09`/`LIMIT-08` extracted |
| [137](#t001-137) | Compound-Poisson law existence/uniqueness, second moment, lattice/integer support, wrapping box excess, and $L\to\infty$ circle-to-line convergence | $d$-dimensional intensive-vs-extensive integrality split ($\kappa w l^{d-1}\to 0$), infinite-line law $\nu_\infty$, and periodized density $g_L$ | `LIMIT-05` (`Ai:2024cnp`) and `LIMIT-03` (`Ai:2020ptm`) extracted |

**Reading guide.** Links below locate the Lean proofs, audit witnesses, and pinned source records. Calculations under **Next** or **Test** describe verified mathematical targets for follow-up tasks (`T001-138`–`T001-145`), not yet formalized in Lean.

---

## T001-130

[Variable-tilt Bessel ratios & pairings](../../../LeanHEP/Topics/StrongCP/Extensions/T001_130.lean#L1471) · [Witness](../../../LeanHEP/Topics/StrongCP/Audits/R001_130.lean#L1) · [Ai:2020ptm](../literature/Ai_2020ptm/claims.yaml#L145) · `CPlimits.tex` L1219, L1441–1451

All five prompt items are complete, with 21/21 `ProvenanceRecord` parity. Along $w(x)=ix e^{-i\varepsilon(x)}$ ($\varepsilon\in[0,\pi/2]$), `ratio_limit_one` forces any finite limit of $I_n/I_m$ to be $1$, `odd_ratio_iff` gives $x\varepsilon(x)\to\infty$ for odd $n-m$, and `even_ratio_iff` / `even_ratio_sufficient` / `even_ratio_necessary` establish the $x^2\varepsilon(x)\to\infty$ threshold for even $n-m$ ($|n|\ne|m|$). Junk-value division `a/0 = 0` never masks a converging path: `sampled` uses $x=k\pi, k\pi+\pi/2$ where $I_m\ne 0$, and `scaled_lower` guarantees eventual nonvanishing on $0<\varepsilon(x)\le\pi/2$ (so neither `R001_130` witness hits denominator zeros in the tail).

**Precondition loci & gaps.** Reversed-sign tilts $\varepsilon\in(-\pi/2,0)$ ($\operatorname{Re} w<0$) flip odd ratios to $-1$ and localize pairings at $2\pi f(\pi)$. The diagonal $|n|=|m|$ and punctured filter `besselIC m ≠ 0` are omitted. `pairing_iff` quantifies over all $2\pi$-periodic $C^1$ tests; individual $\pi$-periodic tests ($f(t+\pi)=f(t)$) converge down to $x^2\varepsilon(x)\to\infty$, and non-periodic $C^1$ / indicator windows on $[-\pi,\pi]$ remain untested.

**Next.** Follow-up task `T001-138`: punctured ratios and $|n|=|m|$, parity subclasses of individual tests, non-periodic/window tests on $[-\pi,\pi]$, left-half-plane comparison, and variable-tilt correlator ratios $C_N(w)/Z_N(w)$ from `T001-102`.

---

## T001-131

[Joint cutoff-period rotor limits](../../../LeanHEP/Topics/StrongCP/Extensions/T001_131.lean#L432) · [Witness](../../../LeanHEP/Topics/StrongCP/Audits/R001_131.lean#L1) · [Ai:2025quf](../literature/Ai_2025quf/claims.yaml#L5) · `clearingcomment.tex` L146–164

All five prompt items are complete, junk-value clean (`Real.sinc 0 = 1`, all divisions guarded), with 15/15 `ProvenanceRecord` parity. `window_exact`, `window_joint`, `window_infinite`, `share_crossings`, `fixed_pairing`, and `periodic_pairing` completely classify periodic joint limits and fixed-endpoint boundary weights.

**Precondition loci & verified regimes.**
- *Dirichlet-mode joint limit:* For `fixedCorrelator` on $[u-L,u+L]\subset(0,\beta)$ with $L/\beta\to 0$, $NL/\beta\to r$, the mode spacing $\pi/\beta$ shifts the interior limit ($d_u/L\to\infty$, $d_u=\min(u,\beta-u)$) to $c\,P(r/2)$ — dilating every Gibbs crossing by a factor of $2$ (at $r=0.5$, periodic gives $1.179\,c$ while Dirichlet gives $0.873\,c$). When $d_u/L\to\gamma\in[1,\infty)$, the image term adds $\frac{c}{2}(P((\gamma+\tfrac12)r)-P((\gamma-\tfrac12)r))$.
- *Thermal winding cancellation:* Averaging `window_exact` over $d=2\pi n$ with weight $e^{-md^2/(2\beta)}$ (`T001-16`) gives $\mathbb{E}[d^2]=\beta/m+O(\beta^2 e^{-\beta/(2m)})$, contributing $+2c\rho$ and canceling the $-2c\rho$ background in `window_infinite` identically across all $\rho\in(0,1/2]$.
- *Maintenance note:* The docstring of `windows_agree_iff` (L865) does not note that the theorem is for unweighted ($f=1$) non-degenerate ($a<b$) windows (already clarified in `claims.yaml` L20 by `R001-131`).

**Next.** Follow-up task `T001-139`: Dirichlet joint limit and boundary-layer regime, thermal winding average, wrapping windows $L>\beta/2$ (via existing `mass_add`/`mass_reflect`), `ContDiffOn [0,β]` relaxation, and general weighted sub-window comparison.

---

## T001-132

[Three-flavour minimized energy & susceptibility](../../../LeanHEP/Topics/StrongCP/Extensions/T001_132.lean#L606) · [Witness](../../../LeanHEP/Topics/StrongCP/Audits/R001_132.lean#L1) · [Ai:2020ptm](../literature/Ai_2020ptm/claims.yaml#L3366) · `CPlimits.tex` L1630–1678, L2166–2171

Global attainment, Lipschitz continuity, $E''(0)=\chi$ for all $A_i,C\ge 0$, the exact $q=\pi$ differentiability criterion `differentiableAt_pi`, and the $O(1/C)$ strong-coupling rate on $|q|<\pi/8$ are proved. On the codimension-2 massless locus ($\ge 2$ of $A_i=0$, or $C=0$ with $\exists A_i=0$), the RHS `T001_110.susceptibility` evaluates via $0/0=0$, matching the genuine $E''(0)=0$ (explicitly witnessed by `R001_132.two_zeros`).

**Precondition loci & gaps.** `box_exists_unique`, `strong_coupling_rate`, and `strong_coupling_uniform` restrict to $|q|<\pi/8$ (omitting $7/8$ of the period), even though `shape` + `slope_unique` cover uniqueness mod $2\pi\mathbb{Z}^3$ on $(-\pi,\pi)$ and `balanced_minimizer` covers $|q|\le\pi/2$. `theta_curvature` (L630) carries unnecessary strict $f>0, B>0$ hypotheses. The linearized formula at `CPlimits.tex` L1677 (`EQ-30`) remains unformalized.

**Maintenance notes.** Two `claims.yaml` links under `Ai:2020ptm#CLAIM-04` (`curvature`, `minEnergy_massless`) lack corresponding `#CLAIM-04` `ProvenanceRecord`s in `T001_132.lean` (14 records vs 16 `lean_refs`). The module header (L16–17) states global odd-$\pi$ differentiability while `deriv_inside`/`differentiableAt_pi` state $|q|<\pi$ and $q=\pi$ separately.

**Next.** Follow-up task `T001-140`: global differentiability iff on all $q\in\mathbb{R}$ with one-sided derivatives at cusps, uniqueness on $(-\pi,\pi)$, strong-coupling rate on $|q|\le\pi/2$, $O(|q|^3)$ Baluni linearization (`EQ-30`), and the physical $(m_u,m_d,m_s,C)$ cusp phase boundary.

---

## T001-133 (`F001-133`)

[Instanton counts vs Wirtinger derivatives](../../../LeanHEP/Topics/StrongCP/Extensions/T001_133.lean#L255) · [Witnesses](../../../LeanHEP/Topics/StrongCP/Audits/R001_133.lean#L1) · [Fix witness](../../../LeanHEP/Topics/StrongCP/Audits/R_F001_133.lean#L1) · [Ai:2020ptm](../literature/Ai_2020ptm/claims.yaml#L41) · `CPlimits.tex` L1112–1151, L1840–1912

`F001-133` completely resolved `R001-133` by restoring `Ai:2020ptm#ASSUMP-02` to `extracted`, removing `ASSUMP-07` from `T001_133` provenance, and documenting the full-product vs excluded-coincidence distinction. Junk-value hygiene is exemplary, with explicit `_hf`/`_hm`/`_hc` guards preventing Bochner-$0$ and $a/0=0$ masking.

**Precondition loci & gaps.**
- *CP-conserving finite-volume poles:* `hZ : partition (scale c) (θ + π) (N + 1) V z ≠ 0` in `finite_comparison` and `averaged_cutoff` fails on an infinite sequence of positive finite volumes $V_N>0$ right at the CP-conserving point $\theta+\alpha=0$ for every odd cutoff $N$ (numerically: $2cmV_N \approx 1.1593, 2.1541, 3.1055$ for $N=1,3,5$).
- *Single-Bessel collapse (`CPlimits.tex` L1901):* The $I_{d+1}$ mixing term in $\partial Z_d/\partial z$ vanishes iff $2r\beta'(r)=\beta(r)$, i.e. $\beta(r)=c\sqrt{r}$.
- *Massless limit:* Polar singularities in $z/|z|$ and $\sqrt{|z|^2}$ cancel identically in $Z_d$, making $Z_d$ smooth through $z=0$.
- *Maintenance note:* 8 representative `ProvenanceRecord`s in `T001_133.lean` vs 23 `lean_refs` in `claims.yaml`.

**Next.** Follow-up task `T001-141`: converse characterization of $\beta(r)=c\sqrt{r}$, finite-volume $Z_N=0$ poles at $\theta+\alpha=0$, smoothness at $z=0$ and $m\to 0^+$ limit, and concrete $[-L,L]^d$ open-box deficit decay with $S(V)\to S$.

---

## T001-134

[Two-flavour vacuum error & residual sign](../../../LeanHEP/Topics/StrongCP/Extensions/T001_134.lean#L306) · [Witness](../../../LeanHEP/Topics/StrongCP/Audits/R001_134.lean#L1) · [Ai:2025quf](../literature/Ai_2025quf/claims.yaml#L271) · `clearingcomment.tex` L200–209

All main theorems are junk-value clean with 20/20 `ProvenanceRecord` parity. `residual_sign`, `unique_iff`, `threshold_inside`, `error_tendsto`, `error_zero_iff`, and `joint_error` fully resolve the fixed-slope path $s=\pi-k(b-a)$ ($k>0, b>a$) and general-$s$ residual cosine sign. (Helper `currentLimit_small` at L531 omits $0\le a$ and relies on $\sqrt{\text{neg}}=0$ for $a<-2c$, never reached by callers; minimizer attainment is only proved in `R001_134.attained`, and `hc` is redundant in `joint_finite`.)

**Verified 2D boundary layer around $(b_n\to a, s_n\to\pi, c_n\to\infty)$.** In dimensionless variables $E_n = c_n|b_n-a|/a^2$ and $D_n = c_n|\pi-s_n|/a$, $|a\sin u_n - J_{\mathrm{approx}}(a,b_n,s_n)|\to 0$ holds **if and only if** every subsequence satisfies: (1) $E_n+D_n\to\infty$, (2) $E_n\to 0$ and $E_n/D_n\to 0$, or (3) $D_n\to 0$ and $\liminf E_n\ge 1$ (pitchfork threshold). In particular, at exact equal masses $b_n=a$ with $s_n=\pi-\delta_n$ ($\delta_n>0$), Condition (2) gives error $O(\delta_n/c_n + c_n^{-2})\to 0$ **unconditionally**, with no lower bound on $c_n\delta_n$.

**Maintenance note.** Header lines L16–17 state *"The product `c(b-a)` decides whether the error vanishes"* without noting that $c\to\infty$ is required (at fixed $c>a/2$, error vanishes at $k=\sqrt{4c^2-a^2}/a^2$) and that oscillatory $c(b-a)$ is not covered by a biconditional.

**Next.** Follow-up task `T001-142`: move `attained` into Extensions, extend to $k\le 0$, $b\uparrow a$, and oscillatory $c(b-a)$, formalize the unconstrained 2D $(E_n,D_n)$ classification, and link `residual_sign` to the $\eta'$ curvature sign flip in `T001-17`.

---

## T001-135

[Truncated fixed-sector Bessel quotient](../../../LeanHEP/Topics/StrongCP/Extensions/T001_135.lean#L683) · [Witness](../../../LeanHEP/Topics/StrongCP/Audits/R001_135.lean#L1) · [Checkpoint report](T001-135.md) · [Ai:2020ptm](../literature/Ai_2020ptm/claims.yaml#L506) · `CPlimits.tex` L2050–2079

Complete and junk-value clean across all five prompt items for equal cutoffs $M_{\mathrm{num}}=M_{\mathrm{den}}=M$ under $|d|/(a+b)\to 0$ (helpers `weight_hasSum`/`weighted_sq_hasSum` omit $a+b>0$ safely away from callers). `all_shifts_iff_escape` and `quotient_error_iff` show that the source's separate tail and flatness assumptions are unnecessary for the equal-cutoff quotient.

**Verified regimes outside stated hypotheses.**
- *Unequal cutoffs (`CPlimits.tex` L2055, L2065):* The paper writes $\overline{\Delta n_1}=M_1$ in the numerator and $\overline{\Delta m_1}=M_2$ in the denominator. For fixed $M_1\ne M_2$ as $a\to\infty$, the truncated shift-1 quotient tends to $(2M_1+1)/(2M_2+1)\ne 1$, breaking `fixed_window_remainders`'s cancellation.
- *Nonzero charge density:* On `R001_135.index_condition_needed` ($a=1, b=n+1, M=n, d=(n+1)^2+n$, where $|d|/(a+b)\to\infty$), `approxRatio true - localRatio = √(2/π) n^{-3/2} + O(n^{-2}) → 0` still converges while `approxRatio false - localRatio → 1`.

**Maintenance notes.** `claims.yaml` `notes:` for `Ai:2020ptm#LIMIT-04` and `#EQ-17` omitted `T001-135` (updated alongside this report). The docstring of `fixed_window_remainders` (L831–833) states positivity of the unshifted retained mass, which is true by `flat_nonneg_scale_den` but not in the theorem's conclusion (also noted in `R001-135`).

**Next.** Follow-up task `T001-143`: unequal cutoffs $M_1\ne M_2$, nonzero charge density $d/(a+b)\to\gamma\in(0,\infty]$, an explicit non-asymptotic bound on `|approxRatio true - localRatio|` without $(|d|+M)^2/b<1$, and single-shift $m\ne 0$ classification.

---

## T001-136

[Large-power trace ratios & graph gauge projectors](../../../LeanHEP/Topics/StrongCP/Extensions/T001_136.lean#L411) · [Witness](../../../LeanHEP/Topics/StrongCP/Audits/R001_136.lean#L1) · [Ai:2024cnp](../literature/Ai_2024cnp/claims.yaml#L1275) · `reply_to_recents.tex` L131–166

Strong classification of Hermitian trace ratios, Perron–Frobenius graph limits (`graph_limit`), single-power trace equality (proved without `Commute P S`), connected-graph projector agreement (`projectors_agree_iff`), and orbit-count rank differences (`rank_difference`).

**Junk-value & precondition loci.**
- *Documented Type-(c) junk-value artifact:* `ratio_converges_iff_symmetric` (L425) yields limit $0$ via $a/0=0$ on spectrally symmetric $S$ where $\operatorname{tr}(S^{2n+1})=0$ identically, even when $\operatorname{tr}(P S^{2n+1})\ne 0$.
- *Minkowski vs Euclidean gap (`Ai:2024cnp#EQ-19`):* `EQ-19` uses unitary Minkowski evolution $U=e^{-iH\Delta t}$ (eigenvalues on $|z|=1$, generic quasi-periodic non-convergence), whereas `graph_limit` covers Euclidean real-symmetric kernels with $T^k>0$.
- *Maintenance note:* `projectors_agree_iff` is linked under both `Ai:2024cnp#ASSUMP-09` and `#LIMIT-08` in `claims.yaml` (28 `lean_refs`), while `T001_136.lean` tags it only under `#ASSUMP-09` (27 `ProvenanceRecord`s).

**Next.** Follow-up task `T001-144`: unitary $e^{-iH\Delta t}$ vs Wick-rotated $e^{(-i-\varepsilon)H\Delta t}$ trace ratios, genuine non-vanishing denominator limits and $O((\rho_2/\rho)^N)$ spectral-gap rates, simple top-modulus eigenvalue classification (including nontrivial 1D characters), and disconnected graphs.

---

## T001-137

[Captured-charge probability laws & wrapping windows](../../../LeanHEP/Topics/StrongCP/Extensions/T001_137.lean#L139) · [Witness](../../../LeanHEP/Topics/StrongCP/Audits/R001_137.lean#L1) · [Ai:2024cnp](../literature/Ai_2024cnp/claims.yaml#L99) · [Ai:2020ptm](../literature/Ai_2020ptm/claims.yaml#L440) · `cpconservation.tex` L606

All theorems are junk-value clean, 19/19 `ProvenanceRecord` parity holds, and `wrapped_phi_tendsto` genuinely proves integrability on Lebesgue `volume` without Bochner-$0$ masking.

**Verified paper-level intensive-vs-extensive integrality split.** For the $d$-dimensional cube window $[0,l]^d$ and box profile of side $w$ ($l\ge w>0$, $\kappa>0$), decomposing by boundary coordinates yields the exact identities
$$-\log F(t) = 2\kappa\sum_{k=0}^d\binom{d}{k}c_k(t)(2w)^k(l-w)^{d-k}, \qquad \mathbb{P}(Q\in\mathbb{Z}) = \exp\!\left(-2\kappa\big((l+w)^d-(l-w)^d\big)\right).$$
- *Intensive limit:* $\lim_{l\to\infty} -l^{-d}\log F(t) = 2\kappa(1-\cos t)$ agrees with the integer-charge gas for all $t\in\mathbb{R}$.
- *Extensive/distributional limit:* At fixed $\kappa,w>0$, $F(2\pi)=\mathbb{P}(Q\in\mathbb{Z})=e^{-4\kappa w}<1$ is constant in $l$ for $d=1$, while for $d\ge 2$ both $F(2\pi)=\exp(-4\kappa d w l^{d-1}+O(l^{d-2}))$ and $\mathbb{P}(Q\in\mathbb{Z})$ decay exponentially to $0$ as $l\to\infty$. Thus $F(2\pi)\to 1 \iff \mathbb{P}(Q\in\mathbb{Z})\to 1 \iff \kappa w l^{d-1}\to 0$ (boundary diluteness, not large subvolume alone).

**Internal gaps.** `[IsFiniteMeasure μ]` prevents `exists_law` from constructing the infinite-line law $\nu_\infty$ on the RHS of `wrapped_phi_tendsto`; `wrapped_eq_capture` assumes a circle density $g$ instead of constructing $g_L(y)=\sum'_{k\in\mathbb{Z}} f(y+kL)$; and `l < L` in the wrapped theorems is an avoidable strict inequality (all hold at $l=L$).

**Next.** Follow-up task `T001-145`: $d$-dimensional intensive-vs-extensive integrality scaling, construction of the infinite-line law $\nu_\infty$ and weak convergence $\nu_L\Rightarrow\nu_\infty$, periodized density $g_L$, and relaxation of $l<L$ / $p\in[0,1]$.

---

## Audit checks

- `./leanhep-cli audit prepare T001-130` through `T001-137` (precondition and Mathlib junk-value lint across all 8 Extension files).
- `./leanhep-cli audit fuzz` on truncated and phase-weighted Bessel quotients (`N=1..6`, `x=25,100,400`), plus independent Python numerical verification of `T001-130`, `T001-131`, `T001-133`, `T001-134`, `T001-135`, and `T001-137` boundary regimes.
- Fresh context-isolated Blind Math Worker verification of the four candidate edge regimes (`T001-137` $d$-dimensional cube scaling, `T001-131` Dirichlet joint limit and thermal winding cancellation, `T001-134` 2D $(E_n,D_n)$ boundary layer, and `T001-135` nonzero charge density and unequal cutoffs).
- Automated `ProvenanceRecord` vs `claims.yaml` parity and zero-`sorry`/zero-`axiom` scan across all 8 Extension and 9 Audit Lean files.
