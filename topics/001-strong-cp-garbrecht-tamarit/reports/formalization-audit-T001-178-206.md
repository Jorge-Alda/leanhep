# Audit of Topic 001: Waves 18 to 20, and what remains open

1 January 2027 · Snapshot [`9d82f636`](https://github.com/Jorge-Alda/leanhep/tree/9d82f636) · @Jorge-Alda · claude-opus-5-6 · high

Scope: the latest wave (Wave 20, `T001-204`–`T001-206`) in detail, and the results of Waves 18 and 19 (`T001-178`–`T001-203`), which had no audit report. Statements marked **[Lean]** are proved in the repository. Statements marked **[calc]** come from calculations made for this audit. They are not formalized, and the new tasks ask them as open questions. The [last section](#audit-checks) says how each was checked.

## Summary

- **State of the topic.** All 484 tasks are completed. The three Wave 20 files compile without errors or warnings. The 24 extension files of Waves 18 to 20 contain no `sorry` and use only the standard axioms.
- **Wave 20 has three scope gaps, and no false theorem was found.** `T001-205` does not treat the claim it was seeded for. `T001-204` changes the window shape and the dimension at the same time. `T001-206` has no kinetic term, so it cannot locate a pole ([details](#wave-20)).
- **The registry holds the text of one side only.** Ai et al. have 640 registered items. The papers that dispute them had none, and were known only through the reply. Five of them are now pinned as sources, and their extraction comes first in Wave 21.
- **The central question stays open.** In the models examined, taking the volume first at fixed charge gives the conventional theory at the angle of lowest energy. This holds for a wider class than before. Whether the premises of Ai et al. force that prescription in QCD is not decided by any result here.
- **Proposals.** 19 tasks, `T001-207`–`T001-225` ([list](#proposed-tasks-wave-21)).

## Wave 20

| Task | What is proved **[Lean]** | What is missing | Follow-up |
| :--- | :--- | :--- | :--- |
| `T001-204` | In one dimension a sharp window gives a susceptibility $\chi_0e^{-m_KR}$ (`sharpSusceptibility_eq_exp`). | The comparison is with the four-dimensional Gaussian window of `T001-199`, so shape and dimension change together. A sharp ball in four dimensions gives $\tfrac12\chi_0(m_KR)^2K_2(m_KR)$. **[calc]** | Noted, not seeded: low weight for the central question |
| `T001-205` | The linear phase allocation for three flavours and its reduced-mass coefficient (`linear_allocation_iff`, `common_coefficient`), and the case of total phase $\pi$. | It was seeded for `Ai:2024cnp#CLAIM-150`. That item (`cpconservation.tex` L885) is about a factor $\sqrt{2/3}$ in the cubic $\eta'\pi\pi$ coupling. It is untested and correctly still `extracted`. | `T001-222` |
| `T001-206` | In a model without kinetic term the uniform mode keeps $m_0^2$ and the other modes shift to $m_0^2\mp g^2$ for real and imaginary coupling. Large-size and volume limits do not commute (`coupled_largeN_and_limits_do_not_commute`). | No propagation, so the pole named in `#CLAIM-131` is not addressed. | `T001-223` |

For `#CLAIM-150`, the ratio of the three-flavour and two-flavour couplings at equal small total angle is $\sqrt{2/3}\,\mu_3/\mu_2$ with $\mu_N=(\sum_i m_i^{-1})^{-1}$. It reaches $\sqrt{2/3}$ only for $m_s\to\infty$, and lies below it for finite positive masses. **[calc]** The printed factor is therefore right as a statement about field normalization at a fixed value of the sine, and approximate as a statement about the full coefficient.

## Evidence on the central question

This updates the [previous list](formalization-audit-T001-153-177.md#evidence-on-the-central-question). Entries are grouped by the position they support. Several have a limited reading on both sides.

### Supports the papers of Ai et al., or limits an objection to them

1. **The fixed-charge limit is well defined in general.** For any continuous energy density with a unique minimum, every fixed charge gives a limit, and the limit does not depend on the charge. **[Lean]** `T001_183.fixedRatio_limit`
2. **It does not depend on the sharp cutoff.** The failures at special angles come from zeros of the sharp cutoff's generating function. Gaussian weights have none. **[Lean]** `T001_182.regGen_gaussReg_pos`
3. **The canonical constraint is consistent in the model tested.** In the two-dimensional SU(2) plane model of `T001-187`, with a potential that respects the constraint, the rephased Hamiltonian preserves the boundary-changing constraint only when its parameter equals the angle. This matches the tie between the two stated in `torus.tex`, once the constraint is imposed. **[Lean]** `T001_202.rephasedHamiltonian_preserves_ker_iff`
4. **The $\eta'$ mass is not lost.** With a kinetic term, restricting the total charge to zero changes only the uniform mode. The decay at large distance keeps $m_0^2+g^2$, and the correlator gains a constant of order $1/V$. **[calc]** This limits the objection of `Benabou:2025viy` that the prescription removes the $\eta'$ mass.
5. **Fixed winding still has exponentially decaying correlations.** In a periodic potential, correlations after the long-time limit decay with the gap at zero angle, for every winding number. **[calc]** This agrees with `#CLAIM-78`, which sees no evidence against a gap at fixed topology.
6. **Some statements in the disputing papers need correction or a premise.**
   - `Aghaie:2026pkf` says a logarithmic term prevents a well-defined ground-state energy. The term is of order $(\log\beta)/\beta$ and vanishes, so the limit exists. It is the energy at zero angle. **[calc]**
   - `Kobakhidze:2026ymc` prints $R^4(R^2+\rho^2)/(R^2+\rho^2)^3$ for the charge of a centred BPST field in a ball. The integral gives $R^4(R^2+3\rho^2)/(R^2+\rho^2)^3$. Both tend to 1. **[calc]**
   - `Bhattacharya:2025qsk` recovers a given angle from a charge that grows with the volume. In the dilute gas the mean charge at a real angle is imaginary, and a real charge density corresponds to an imaginary angle. The ratio limit is **[Lean]** (`T001_143.exact_shift_finite_density`); this reading of it is **[calc]**.
   - The same paper expects $2\pi$ periodicity with open boundaries. The open Gaussian U(1) integral without a boundary variable is not periodic. **[Lean]** `T001_165.openFull_vs_order1_vs_order2` See item 5 of the next list for the other reading.

### Supports the conventional position, or limits the conclusion of Ai et al.

1. **Volume first selects one conventional theory.** The limit in item 1 above is the conventional expectation at the energy minimum. **[Lean]** `T001_183.fixedRatio_limit` The first correction is of order $1/V$ and is fixed by derivatives at the same angle. **[calc]**
2. **The local weight changes.** In two-dimensional U(1), conditioning on the edge of a window gives the unrestricted theory its angle, and gives the fixed-charge theory the angle zero. **[Lean]** `T001_184.part2_limit_hasRealExpConditionalForm_zero` The two orders agree for local second moments of the gas only at multiples of $2\pi$. **[Lean]** `T001_196.order_agreement_iff`
3. **Boundary independence and a response to the angle occur together.** Weakly coupled finite-range lattice models in any dimension have local expectations that forget the boundary exponentially fast. **[Lean]** `T001_192.cubeExpectation_common_limit` A U(1) plaquette charge in one plane responds to a real angle with slope $i/2$ per site. **[Lean]** `T001_192.openFaceCharge_response` No integer charge and no order of limits enters. The models are at strong coupling.
4. **Connectedness does not fix the phase or the order.** In the U(1) interval model invariance under connected transformations leaves the phase free (`T001-186`, **[Lean]**). For normalized integrals, two connected domains can give different answers, and the difference comes from the order of limits. **[calc]** `T001-189` proves agreement of both orders under absolute integrability for unnormalized integrals only.
5. **A boundary variable restores periodicity.** Adding an integer variable on the boundary of the open U(1) model makes window expectations $2\pi$-periodic in the large-volume limit, for either stiffness tested. They equal the conventional ones. At a fixed value of that variable they approach those of zero angle. **[calc]** This is the mechanism proposed in `Kobakhidze:2026ymc`, in a two-dimensional Abelian model.
6. **Finite action has probability zero.** In infinite-volume product measures the total action is almost surely infinite. Conditioning on bounded total action drives every local field to its classical minimum. **[calc]** This concerns the step from finite action to integer charge. It does not test a semiclassical expansion, where finite action refers to the background and not to typical fields.
7. **Fixed windows of charge lose all weight at zero angle.** **[Lean]** `T001_188.principalWindow_fixed` Ai et al. define the sum by its limit, so this is not a refutation.

### Assessment

The conditional statement of the previous audit now has wider support: **if** volume first is adopted, the local predictions of these models are those of the conventional theory at the energy minimum. They conserve $CP$ when that minimum is a symmetric point. **If** the sum is taken first, or if open boundaries carry their own variables, the same models depend on the angle.

Three premises separate the two positions. None is settled for four-dimensional QCD.

| Premise | Result that would favour Ai et al. | Result that would count against them | Status | Tasks |
| :--- | :--- | :--- | :--- | :--- |
| Finite action in infinite volume is the source of integer charge, so the volume must come first | A formulation beyond semiclassics in which the condition is consistent and not trivial | The condition has probability zero or changes local physics | Open. Lattice calculation points to the second; semiclassics untested | 212, 214, 217 |
| Transformations that are nonzero at the boundary are redundancies, which fixes the phase | The phase is forced for a simple group and the spectrum survives | Each phase gives a consistent theory, or the constraint removes the spectrum | Mixed. Consistent once imposed (187, 202); not forced in U(1) (186) | 212, 220, 221 |
| Boundaries do not carry extra variables that restore the integer charge | Bulk results are unchanged by such variables | The variables restore the conventional angle | Open in four dimensions. In 2D U(1) they restore it | 207, 210, 225 |

Two questions of the previous audit can be narrowed:

| Question | Answer in the models | What remains |
| :--- | :--- | :--- |
| Is volume first a theory of its own? | No. It equals the theory at the energy minimum when that minimum is unique. | Corrections at finite volume (`T001-215`); weights from chiral theory (`T001-216`) |
| Does dependence on the angle persist without integer sectors? | Yes, in 2D U(1) and for U(1) plaquettes at strong coupling. | A non-Abelian charge in four dimensions (`T001-219`); the continuum (Topic 002) |

## Registry coverage

| Source | Items | Claims, equations or definitions with no Lean link |
| :--- | ---: | ---: |
| `Ai:2020ptm` | 71 | 1 |
| `Ai:2022htq` | 27 | 6 |
| `Ai:2024cnp` | 405 | 196 |
| `Ai:2024vfa` | 117 | 53 |
| `Ai:2025quf` | 20 | 0 |
| Papers that dispute them (five pinned today) | 0 | — |

- **Existing results without links.** `T001-194` treats the formulas `EQ-26`–`EQ-44` of the reply, and those items have no link. `T001-213` goes through all such cases.
- **Missing text.** The reply's section on the rotor, boundary data and canonical conditions (`reply_to_recents.tex` L60–168) is only partly registered. It holds the reply's own argument for two of the three premises above (`T001-212`). The dilute-gas part of `cpconservation.tex` (L318–537) is also partly registered. It was not seeded, because `T001-182`–`T001-185` and `T001-194` test its formulas.
- **Sources pinned for this audit.** `Bhattacharya:2025qsk`, `Khoze:2025auv`, `Aghaie:2026pkf`, `Kobakhidze:2026ymc` and `Benabou:2025viy`, with hashes in `sources.lock.json` and empty `claims.yaml` files.
- **Reading status.** For this audit the argument sections of these papers were read, not every page. Their statements above are paraphrases until the extraction tasks record them.

## Proposed tasks (Wave 21)

Every calculation task asks for a result and accepts any outcome.

| Task | Question | Why |
| :--- | :--- | :--- |
| `T001-207`–`T001-211` | Extract the arguments of the five disputing papers, one each | Both sides need registered text |
| `T001-212` | Extract `reply_to_recents.tex` L60–168 | The reply's premises on boundaries and canonical quantization |
| `T001-213` | Link registered items to existing Lean results | 256 items without links, 255 of them in the three files covered |
| `T001-214` | Probability of finite total action, and the effect of conditioning on it | First premise |
| `T001-215` | The $1/V$ term of fixed-charge expectations | What fixed-charge data can determine |
| `T001-216` | Two-flavour chiral sector weights in both orders | First test away from the dilute gas |
| `T001-217` | Normalized expectations on a connected domain with growing barriers | Contour argument of `#CLAIM-12`–`#CLAIM-22` |
| `T001-218` | Long-time form at fixed winding and at fixed angle | `#CLAIM-74`–`#CLAIM-78` against the power prefactor |
| `T001-219` | Response of a local SU(2) charge density in four dimensions | Non-Abelian case of `T001-192` |
| `T001-220` | SU(2) chain with independent or identified endpoints | Second premise |
| `T001-221` | SO(3) on a circle | Second premise, simple group with a discrete phase |
| `T001-222` | Cubic coefficient for two and three flavours | The untested `#CLAIM-150` |
| `T001-223` | Pseudoscalar with kinetic term and zero total charge | Pole and volume corrections |
| `T001-224` | BPST charge in a ball | Checks a printed formula |
| `T001-225` | Open U(1) window with an integer boundary variable | Third premise |

`T001-222` needs `T001-205`, and `T001-223` needs `T001-206`. `T001-224` and `T001-225` wait for the extraction of the papers they test. The rest can start now.

**Considered and not proposed:** the sharp ball in four dimensions (small effect); conditional distributions of fixed-charge limits for general lattice models (too large for one task); integrality of winding for all smooth maps (accepted by both sides); charge growing with the volume (`T001-143` covers the formula, so a link is enough); `Ringwald:2026apz` and `Albandea:2024fui` (extract after the first five if gaps remain).

**What this wave cannot decide.** No task constructs four-dimensional QCD or takes a continuum limit. Results on the three premises can show that a step fails, or that it is consistent, in a stated model. Carrying either outcome to QCD needs a separate argument.

## Corrections needed elsewhere

- **BACKLOG.** Statuses for Waves 17 to 20 and the description of `#CLAIM-150` were out of date. Corrected with this audit.
- **`reports/preliminary-report.tex`** is dated 28 December 2026 and does not include Waves 18 to 20. Not changed.
- **`claims.yaml`.** No item was changed. `T001-213` covers the links and a note on `#CLAIM-150`.

## Audit checks

- `lake env lean` on `T001_204`, `T001_205` and `T001_206`: no errors, no warnings.
- Axioms of 6004 theorems in `T001_182`–`T001_192` and `T001_194`–`T001_206`: only `propext`, `Classical.choice` and `Quot.sound`. The other 21 files were loaded from existing builds.
- No `sorry`, `admit` or `native_decide` in those files. All 3020 Lean links in the registry resolve.
- Literature provenance: `./leanhep-cli lit verify --topic 001` passes with the five new sources.
- **Not completed:** a local `./leanhep-cli verify --topic 001` was stopped after about 40 minutes, before it gave a result. The CI run on the pull request performs this check.
- **[calc]** items 1 and 6 of the second list, items 4 and 5 of the first, the normalized integrals in item 4 of the second, and the ratio for `#CLAIM-150` were derived by a blind worker that saw only neutral formulas. All except the last, and the correlation decay in item 5, were also checked numerically.
- **[calc]** for the sharp ball, the charge density (one value, 0.5), the BPST charge in a ball and the boundary variable (stiffness 0.3 and 2, angles 1 and $2\pi+1$) were checked numerically by the auditor only. The logarithmic term was read from the printed formula.
- Theorem statements cited above were read for this audit. The files of Waves 18 and 19 were not reviewed again line by line; they rest on their certified reviews.
