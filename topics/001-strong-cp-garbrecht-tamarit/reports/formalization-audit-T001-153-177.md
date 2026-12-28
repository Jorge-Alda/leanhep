# Audit of Topic 001: Waves 16 and 17, and what a verdict still needs

28 December 2026 · Snapshot [`76603696`](https://github.com/Jorge-Alda/leanhep/tree/76603696) · @Jorge-Alda · claude-opus-5-6 · high

Scope: `T001-153`–`T001-177` with their fixes, the claims registry, and the cached LaTeX sources. Statements marked **[Lean]** are proved in the repository. Statements marked **[calc]** come from calculations made for this audit, checked numerically and by a blind worker that saw only neutral formulas. They are not formalized, and the new tasks ask them as open questions.

## Summary

- **State of the waves.** 24 of 25 tasks are certified. `T001-176` waits for the review `R-F001-176` of its fix. No false or vacuous headline theorem was found, and no claim has a wrong status. Several notes are out of date ([list](#registry-corrections)).
- **Largest gap: the papers' central arguments are not in the registry.** The derivation of the order of limits, the step that removes $\theta$ in canonical quantization, and most of the reply have never been extracted. The topic has tested consequences of these arguments more than the arguments ([details](#registry-coverage)).
- **What the models say so far.** In the solvable models examined here, taking the volume first at a fixed charge gives the conventional theory at the angle that minimizes its energy. The $\theta$-dependence is absent there because the prescription selects one angle, and conventional local physics still depends on $\theta$ in the same models.
- **What this does not say.** It does not decide which prescription QCD follows. That depends on premises that finite models can test for consistency but cannot settle for four-dimensional QCD.
- **Proposals.** 16 tasks (`T001-178`–`T001-193`, Wave 18) and 2 anomalies (`ANOM-001-19`, `ANOM-001-20`, both `proposed`).

## Evidence on the central question

### In favour of the papers

1. **The fixed-charge limit is well defined.** Window expectations at fixed total charge have a large-volume limit that does not depend on the charge. **[Lean]** `T001_165.tendsto_E_fixedQ_expObs`
2. **The failures at rational angles come from the sharp cutoff.** `ANOM-001-01` and `-07`, and the oscillation in `T001-165`, occur where $\sum_{|Q|\le N}e^{iQ\theta}=0$. With weights $r^{|Q|}$ or a Gaussian the corresponding sum is positive at every real angle, and the volume-first limit exists and is independent of $\theta$. **[calc]** The preliminary report presents these failures as sensitivity of the physics. They are sensitivity to one choice of regulator, although a triangular cutoff of integer width also has zeros.
3. **The convolution law is asymptotically right in the Gaussian lattice model.** `T001-164` proves that it fails, and the registry says only that. The relative error is close to $2\exp[-P_1P_2/(2\beta(P_1+P_2))]$: about $7\cdot10^{-4}$ at $\beta=0.5$, $P_1=P_2=16$. **[calc]**
4. **Inputs confirmed.** BPST duality, unit charge, the zero mode and its norm (`T001-160`–`T001-162`), the divergence form of the charge density (`T001-171`) and the rephasing algebra (`T001-173`, `T001-174`) hold under explicit hypotheses. **[Lean]** Both sides of the dispute use most of them.
5. **One reading of the canonical argument removes $\theta$.** If all gauge functions act on the potential alone and strict invariance is imposed, no phase is left. **[calc]** The cost is in item 5 below.

### Against the papers, or limiting their conclusion

1. **Volume first selects an angle.** Let $Z(\theta,V)=e^{-Vf(\theta)}$ with a unique nondegenerate minimum $\theta_0$. At fixed charge, and at any fixed summable regulator whose sum does not vanish, normalized expectations tend to their value at $\theta_0$. No Bessel form or dilute gas is needed. **[calc]** The two-dimensional case is **[Lean]**: `tendsto_EWindowTrunc_atTop_P2_of_dirichlet_ne_zero`.
2. **Open boundaries give the conventional answer in two dimensions.** The unrestricted integral has no integer sectors and no order of limits. In the Gaussian U(1) model it equals the sum-first limit for $|\gamma|<\pi$ and depends on $\gamma$. **[Lean]** `openFullExpA_independent_of_P2`, `openFull_vs_order1_vs_order2`. This is close to the "no boundary conditions" setting that the papers prefer. It uses the factorization special to two dimensions, and the Wilson version is not derived from an integral.
3. **The local weight changes.** Given the holonomy on the window's edge, the unrestricted integral weights the window charge $k$ by $e^{i\gamma k}$. The volume-first prescription weights it as $\gamma=0$. **[calc]** The papers derive $e^{i\theta\Delta n}$ from factorization over subvolumes and then obtain a local weight without $\theta$.
4. **A difference of angles stays observable.** An angle that differs between a window and its exterior survives at fixed total charge. **[Lean]** `tendsto_E_fixedQ_tilted_expObs`
5. **The canonical step needs more than connectedness.** The argument at `torus.tex` L653–700 says that all gauge transformations become connected to the identity when transition functions may change, so the phase under unit winding is fixed. In a one-dimensional U(1) model **[calc]**:

   | Gauge functions act on | Condition on states | Energy levels |
   | :--- | :--- | :--- |
   | potential only, all functions | strict invariance | one level |
   | potential and transition phase | strict invariance | $\tfrac12(n-b)^2$, depends on $b$ mod 1 |
   | potential, integer winding only | phase $e^{isn}$ | $\tfrac12(n+s/2\pi-b)^2$ |

   Connectedness alone does not fix the phase. What fixes it is strict invariance, together with the choice of basis in which it is imposed. For a simple gauge group and a field-dependent surface term the answer may differ, and **no Lean file covers this step**.
6. **Fixed charge has vanishing weight.** At zero angle the probability of $|Q|\le N$ falls like $(2N+1)/\sqrt{4\pi\kappa\Omega}$ in the dilute gas. **[calc]** This is relevant to the inference from finite action to integer sectors. It is not a refutation, because the papers define the sum by its limit.

### Assessment

The models support a conditional statement: **if** the volume-first prescription is adopted, its local predictions are those of the conventional theory at the energy minimum, which conserves $CP$ when that minimum is a symmetric point. The open questions are whether the papers' premises force that prescription, and whether canonical quantization does so independently. Neither has been tested at the level of the papers' own argument.

| Question | Result that would favour the papers | Result that would count against them | Tasks |
| :--- | :--- | :--- | :--- |
| Does a connected integration cycle fix the order of limits? | A stated hypothesis selects volume first | Both orders are compatible with the same cycle | 178, 188, 189 |
| Is the volume-first state consistent with the local $\theta$ weight? | The conditional weights carry $\theta$, or the source's premises do not require it | The conditional weights are those of another angle | 184 |
| Is the volume-first limit robust? | It exists for a natural class of regulators | It depends on the regulator within that class | 182 |
| Is it a theory of its own? | It differs from every fixed-angle theory | It equals the theory at the energy minimum | 183, 185 |
| Does canonical quantization fix the phase? | The premises force $\theta-\theta_\Pi$ and leave the physical spectrum intact | The phase is a choice, or the constraint removes the spectrum | 179, 186, 187 |
| Do boundary data matter without integer sectors? | $\theta$-dependence disappears in the open infinite-volume limit | It persists and is independent of the boundary | 190, 192 |

A task can also return a mixed answer. None of them establishes a statement about continuum QCD.

## Registry coverage

Lines of each section that lie inside a `source_ref`:

| Source | Lines | Content | Covered |
| :--- | :--- | :--- | :--- |
| `cpconservation.tex` | L207–319 | Topological quantization, contour, finite spacetimes | 0 of 113 |
| `cpconservation.tex` | L690–1201 | Effective theory, objections and answers | 0 of 512 |
| `reply_to_recents.tex` | L168–379 | Factorization, partition function, boundary conditions | 0 of 212 |
| `torus.tex` | L653–702 | Changes of the transition function, removal of $\theta$ | 0 of 50 |
| `torus.tex` | L884–1016 | Path-integral appendix | 0 of 133 |
| `CP_proceedings_arxiv.tex` | L164–185 | Discussion | 6 lines |

`T001-178`–`T001-181` extract these ranges. They come first: `T001-186`, `T001-188` and `T001-189` depend on them, and `T001-187` depends on `T001-186`.

The registry has 197 items: 98 `partially_proved`, 36 `encoded_as_hypothesis`, 36 `extracted`, 10 `defined`, 10 `extended`, 7 `audited`. All 2302 Lean links name a declaration that occurs in the cited file.

## Wave 16

| Task | Established | What remains | Bearing on the verdict |
| :--- | :--- | :--- | :--- |
| `T001-153` | 14 of 16 statuses reassessed; `Ai:2024cnp#DEF-02` and `#DEF-03` stay `extracted` | Nothing mathematical | None |
| `T001-154` | Tail crossings on fixed rays, bounds on $M_0(x)$, growing-order limit $I_n/I_0\to e^{-s/2}$ for $n^2/x\to s$ | Leading constant of $M_0$ near the root | Small: neglecting the index needs $n^2\ll\kappa\Omega_2$, more than the printed condition when $\Delta n$ grows |
| `T001-155` | Variances, tilt classification; at a noncancelling cutoff the volume-first density is independent of $\theta$ iff $x\varepsilon\to\infty$ | Cutoff growing with the volume | Moderate |
| `T001-156` | $\ell^1$ convolution semigroups are $\exp(tP)$ without a domination assumption | Derive convolution from a gauge model | Moderate: strengthens the Bessel derivation and shows that convolution does not fix the phase |
| `T001-157` | Charged-pion coupling at finite anomaly strength | Upper branch and lifts for $s>\pi$ | None: takes the phase $\xi$ as input |
| `T001-158` | General-$N_f$ cusps, eigenvalue bounds, global energy gap | Minimizer shift for $\lvert t\rvert\ge\pi/2$, definiteness at arbitrary minimizers | None: same reason |
| `T001-159` | Boundary-constant SU(2) maps of every degree, SU(N) embedding, homotopy invariance | Integrality for a **general** smooth map | Small: a standard fact that the papers assume |

## Wave 17

| Task | Established | What remains | Bearing on the verdict |
| :--- | :--- | :--- | :--- |
| `T001-160`–`T001-162` | Duality, charge and zero mode of the BPST field | Parity map between the two fields; continuum resolvent | Confirms inputs |
| `T001-163` | Zero-mode approximation in finite chiral blocks | Splitting as a function of separation | Small: no $\theta$ in the model |
| `T001-164` | Integer charge on the torus and noninteger charge with open boundaries; failure of exact convolution | Large-volume rate; Wilson weight for all sizes; link integral | Direct |
| `T001-165` | Both limit orders, open boundary, tilted exterior, source derivatives | Other regulators, conditional weights, Wilson limits | Direct |
| `T001-166` | Periodic, fixed and open boundary data in the rotor | Derivation of the vertex insertion | Direct, but see below |
| `T001-167` | Endpoint data and flux through timelike sides, Abelian | Non-Abelian case | Kinematics |
| `T001-168`, `T001-169` | Smeared Gauss law with surface terms, classical evolution | Hermitian example on the torus; quantum constraint | Moderate |
| `T001-170` | Haar projector for compact groups on finite graphs | Transfer operator of infinite rank | Small: no $\theta$ |
| `T001-171`, `T001-172` | Four-dimensional charge as face data; constant and twisted fluxes | Integrality for general non-Abelian transition functions | Small |
| `T001-173`–`T001-175` | Variation of $W$, rephasing with domains, gauge-slice products | Nonperiodic transformations | Moderate: supports the change of basis; equal spectra hold only at fixed difference of angles |
| `T001-176` | Dirac modes on a rotated contour | Review `R-F001-176` | None |
| `T001-177` | Which bounded observables mix Bloch angles | A physical evolution | Moderate: that observables commute with large gauge transformations stays an input |

**Vertex phase in `T001-166`.** The insertion is postulated, and the cutoff acts on the total charge. Cutting the charge that remains after the zero mode is removed gives $\xi=\theta$ instead of $-\alpha$ at every volume. **[calc]** The result $\xi=-\bar\alpha$ in this model therefore depends on which index is cut. The total charge is the natural index in the papers. `T001-191` derives the insertion.

**Boundary-charge examples in `T001-168` and `T001-169`.** The fields with growing surface charge are not periodic. They are box examples and not evidence against the torus argument.

## Proposed anomalies

- [`ANOM-001-19`](../anomalies/ANOM-001-19.yaml): four sign or power errors in `reply_to_recents.tex` L203–305. The printed volume-first correlator contradicts `cpconservation.tex` L551–552. The $CP$ argument is unaffected.
- [`ANOM-001-20`](../anomalies/ANOM-001-20.yaml): the factor $(-1)^{N_f}$ per instanton needs a stated fermion regulator. With a regulator mass of the same sign it is absent, and the reference angle of the conventional result moves by $N_f\pi$. The volume-first limit is unaffected.

Considered and not filed:

- The step at `torus.tex` L671. The U(1) model shows a possible gap, but the premises are not registered and the non-Abelian case is open. Decide after `T001-179`, `T001-186` and `T001-187`.
- The massive-correlator susceptibility at `cpconservation.tex` L1121–1135. The integral is correct (the printed cutoff $e^{-R^2/r^2}$ should be $e^{-r^2/R^2}$). At fixed $m_K>0$ it vanishes for large $R$, while `eq:chi_omega_1` gives $2\kappa$ for every finite subvolume, so agreement requires $m_K\to0$. The text allows $m_K$ to be a volume regulator, so this is a missing qualification.
- `cpconservation.tex` L349 and L353: the BPST field strength lacks a square in its denominator, and $\mathrm{tr}\,FF$ is printed with a negative sign. Typographical; `T001-160` and `T001-161` give the correct forms.

## Registry corrections

For `T001-193`. Each was checked against the file.

1. `Ai:2024vfa#CLAIM-01`: the note says the four-dimensional charge argument is unproved, and no `T001_171` declaration is linked. `T001-171` proves the reduction; integrality of the winding is what remains.
2. `Ai:2024vfa#DEF-03`, `#EQ-07`: `T001_171.FaceGlued` and `CocycleCentral` quantify over whole hyperplanes, not closed faces. State this.
3. `Ai:2024vfa#ASSUMP-04`, `#ASSUMP-05`: link the `T001-171` results that avoid these assumptions.
4. `Ai:2024vfa#CLAIM-03`: say that the SU(2) example is not torus-periodic.
5. `Ai:2024cnp#EQ-14`, `Ai:2020ptm#EQ-08`: the convolution failure lacks its size dependence. Refer to `T001-190`.
6. `Ai:2024cnp#EQ-02`: the Wilson open-boundary expectations are closed-form definitions, not evaluated integrals. The limit-order results use unwrapped Gaussian variables.
7. `Ai:2022htq#EQ-07`, `#CLAIM-02`: state that the insertion is postulated and which index is cut.
8. `Ai:2025quf#EQ-06`: "Negative s and the mirror minimum at s = pi are not stated" applies to `T001-150` only.
9. `Ai:2025quf#EQ-12`: the bound 5/96 is superseded by 1/24 in the same note.
10. `Ai:2020ptm#CLAIM-06`: link `commutes_iff_selection` in `Audits/R001_177.lean`.
11. Docstrings to list, not edit: `T001_149.lean` L33 (domination is now proved in `T001_156`), `T001_157.lean` header ("full" classification), `T001_158.lean` L32 ("sharp" eigenvalue bounds), `T001_165.openFull_vs_order1_vs_order2` (contains no volume-first statement).
12. Source corrections with no anomaly entry: `torus.tex` L605 (prefactor $g$) and `CPlimits.tex` L2284, L2291 (sign).

The preliminary report should also describe the odd-root failures as specific to cutoffs with a vanishing leading sum. This audit did not edit it.

## Not proposed

- Sequels to `T001-154`, `T001-157` and `T001-158`: they refine side results.
- Integrality of the winding for a general smooth SU(2) map (from `T001-159` and `T001-171`): standard mathematics, accepted by both sides. Listed as a candidate in the backlog.

## Audit checks

- Lean: the nine Wave 16 and 17 files without current build output were compiled one by one, with no errors. The other 15 were loaded from existing build output. All 3797 theorems in the 24 files use only `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry`, `admit` or `native_decide` in the Wave 16 and 17 extension files (text search).
- Theorem statements, prompts, reviews and registry notes were read for every task by four read-only subagents. Proof bodies were not audited. The registry corrections above were rechecked at source.
- Numerical checks: regulated and sharp sector sums at $\theta=2\pi/3$, Gaussian width growing with the volume, a non-Bessel free energy, the convolution error, the massive-correlator integral, and the signs of `ANOM-001-19`.
- `lake build` and `./leanhep-cli verify` for the whole project were not run.
