# Formalization audit of Wave 15 Strong CP tasks (`T001-146`–`T001-152`)

26 December 2026 · Snapshot [`74c2a3d`](https://github.com/Jorge-Alda/leanhep/tree/74c2a3d) · @Jorge-Alda · Gemini Helium · high

All seven Wave 15 tasks (`T001-146`–`T001-152`, with `T001-146` completed via `F001-146` / `R-F001-146` and `R001-148` merged on `main`) are sorry-free, axiom-clean, and adversarially certified (`REPORT.md` at `2026-12-26T09:01:31Z` shows `0 / 0 / 0 / 356` micro-tasks).

The sharpest **remaining technical gaps** are:
1. the unformalized **complex `ℓ¹(ℤ)` automatic-domination theorem** left as informal prose in `T001_149.lean` L35–57 (`R001-149`);
2. the missing **fixed-ratio crossing (`M/x = A > e`)** and explicit **`M₀(x)` threshold bounds** in `T001-147`;
3. **general-$N_f$ cusp criteria at `t = π`**, **full Hessian spectrum**, and **minimized-energy `|E_cos + C - E_quad|` error bounds** in `T001-151`;
4. the **2D boundary-layer error**, **`s ∉ [0, π]` / `sin u < 0`**, and **`c ≤ min(a,b)`** regimes for `Re K` in `T001-150`;
5. **boundary-constant (vs periodic) maps**, **`SU(N)` (`N ≥ 3`) embeddings**, and **general-map winding integrality** in `T001-152`; and
6. **`T001-148`'s `q = 0` junk-value conventions**, `ε = 0, π` exclusion, and unformalized antiparticle/cross variances.

The sharpest **report, registry, and extraction gaps** are:
- **`ProvenanceRecord` parity (resolved by Option A):** the six Wave 15 Lean files carry **26** in-file `ProvenanceRecord`s vs **96** `claims.yaml` links at `74c2a3d`. Under Option A, `claims.yaml` is now the single source of truth for full `lean_refs` lists and `ProvenanceRecord`s cover headline declarations only (no backfill required); every `ProvenanceRecord` that is present continues to be validated by `prose.py`.
- **Stale `extracted` statuses in `REPORT.md` / `claims.yaml`:** **16** items marked `extracted` across `Ai:2020ptm` (7), `Ai:2024cnp` (6), and `Ai:2024vfa` (3) already carry `lean_refs` (between 2 and 47 links each, including `Ai:2020ptm#LIMIT-04` with 27 links and `#CLAIM-04` with 6 links).
- **`REPORT.md` status:** refreshed at `74c2a3d` (`2026-12-26T09:01:31Z`) to `0 / 0 / 0 / 356` micro-tasks once `R001-148`, `F001-146` (PR #791), and `R-F001-146` (PR #793) merged.
- **Stale `BACKLOG.md` counts:** the reference footer previously listed `29 ASSUMP-*` and `27 LIMIT-*` without `lean_refs` (`12` and `9` in `Ai:2020ptm`); the live count is **`19 ASSUMP-*` and `17 LIMIT-*`** (`5` and `3` in `Ai:2020ptm`).

| Task | Status | Established in Lean / Registry | First remaining step | Source / Registry coverage |
| :--- | :--- | :--- | :--- | :--- |
| [`T001-146`](#t001-146) | Certified (`F001-146` / `R-F001-146`) | 15 original links (6 repaired in PR #769) + `F001-146` follow-up links/notes; `T001_126.guarded_eq` removed | Reassess the 16 `extracted` items carrying `lean_refs` ([`T001-153`](../tasks/T001-153.yaml)) | `Ai:2020ptm`, `Ai:2024cnp`, `Ai:2025quf` |
| [`T001-147`](#t001-147) | Certified (`R001-147`) | All-order Hankel expansion of `√(2πx)e^{-x}I_n(x)` & `I_n/I_0`; sharp `x²-(e-1)x ≤ 1/12` tail-bound iff & persistence threshold `M₀` | Fixed-ratio crossing (`M/x = A > e`), explicit `M₀(x)` asymptotics, equality check for `M < M₀`, uniformity in `n` | `EQ-16` partial, `LIMIT-04` **extracted** (27 refs) |
| [`T001-148`](#t001-148) | Certified (`R001-148`) | Arbitrary-$N_f$ sector & full sums, sum-first densities & bilinear relative fluctuation, open-RHP ray classification, imaginary-axis non-convergence | Guard `q ≠ 0` cleanly in axis lemmas, cover `ε = 0, π` & non-fixed rays, antiparticle/charge variance & L2182 fix note | `EQ-06`, `EQ-19` partial |
| [`T001-149`](#t001-149) | Certified (`R001-149`) | Direct convolution → recurrence on `[0,∞)`, `BoundedSlopes` vs domination, `WeakAnsatz`/complex variants, Taylor reconstruction & non-uniqueness | Formalize the informal complex `ℓ¹(ℤ)` automatic-domination theorem (`G_t = exp(tP)`); Taylor reconstruction for complex/`WeakAnsatz` | `EQ-10`/`11` partial, `ASSUMP-05/06/07` hypothesis |
| [`T001-150`](#t001-150) | Certified (`R001-150`) | Finite-$c$ `Re K` zero iff (on `cos((u-v)/4)≠0`), `4π` lift lattice, Lipschitz `K*`, uniform `arcsin(min(a,b)/c)` bound, `U₀e^{iP}` phase shift | 2D boundary layer of `T001-142`, `s ∉ [0,π]` / mirror `(-π,0)` / `c ≤ min(a,b)` bounds, `A+B=0` regularization | `CLAIM-01` partial, `EQ-06` extended, `LIMIT-01` hypothesis |
| [`T001-151`](#t001-151) | Certified (`R001-151`) | Full $N_f$ mass + auxiliary-field elimination, `s = ±1` covariance iff, `E''(0)=χ`, `n=3` `t=π` cusp thresholds & `A=(1,1,1), C=1/4` witness | General-$N_f$ `t=π` cusp criterion, full Hessian spectrum / positivity, sharp `1/24` & minimized-energy error, kink size | `EQ-09`/`10`/`12` partial, `ASSUMP-03` hypothesis |
| [`T001-152`](#t001-152) | Certified (`R001-152`) | Arbitrary `N×N` / cyclic-algebra CS transgression & winding additivity; smooth periodic `SU(2)` maps `U_k` with `W[U_k] = k` | Boundary-constant (`U|∂[0,1]³ = I`) maps, `SU(N)` (`N ≥ 3`) embeddings, general-map integrality, non-periodic boundary term | `EQ-06`, `CLAIM-01` partial |

**Reading guide.** Links below locate the Lean proofs, audit witnesses, and pinned source records. Items under **Next** describe verified mathematical or maintenance follow-ups seeded as Wave 16 tasks (`T001-153`–`T001-159`) in [`notes/BACKLOG.md`](../notes/BACKLOG.md), not yet formalized in Lean.

---

## Cross-Cutting Report, Registry & Parity Audit

### 1. `REPORT.md` Snapshot at `74c2a3d`

`topics/001-strong-cp-garbrecht-tamarit/REPORT.md` is auto-generated by `./leanhep-cli report` and was **not** hand-edited. Prior to PR #789 (`R001-148`), PR #791 (`F001-146`), and PR #793 (`R-F001-146`), it lagged at `3 / 2 / 1 / 349`; at `74c2a3d` (`2026-12-26T09:01:31Z`) it reports `0 / 0 / 0 / 356` micro-tasks and `79` partially proved claims (and will update again once Wave 16 tasks `T001-153`–`T001-159` merge).

### 2. `ProvenanceRecord` vs `claims.yaml` Parity (Wave 15)

All 96 Wave 15 `declaration:` entries in `claims.yaml` resolve cleanly in Lean (0 missing declarations, 0 broken refs across all 5 papers). However, **every** Wave 15 Extension file has fewer in-file `ProvenanceRecord`s than `claims.yaml` links:

| File | `claims.yaml` links | `ProvenanceRecord`s | Missing claim groups / notable omissions |
| :--- | :---: | :---: | :--- |
| `T001_147.lean` | 14 | 5 | `EQ-16`: 7 omitted (`a_succ`, `rPoly_zero`, `rPoly_one_eval`, `rPoly_two_eval`, `rPoly_convolution`, `rPoly_three_eval`, `tail_lt_printedBound_of`); `LIMIT-04`: 0/2 (`printedBound_threshold`, `tail_lt_printedBound_iff_forall`) |
| `T001_148.lean` | 6 | 2 | `EQ-06`: 1 omitted (`hasSum_sectors`); `EQ-19`: 3 omitted (`fluctuation_domain`, `sumFirst_densities`, `sumFirst_fluctuation`) |
| `T001_149.lean` | 19 | 2 | `ASSUMP-05` (0/1), `ASSUMP-06` (0/2), `ASSUMP-07` (0/5), `EQ-10` (1/7), `EQ-11` (1/4) |
| `T001_150.lean` | 14 | 6 | `CLAIM-01`: 4 omitted (`K_eq_Kang`, `K_lattice`, `pi_boundary_min`, `singular_lift`); `EQ-06`: 4 omitted (`K_constrained`, `K_min_error_linear`, `Kstar_lipschitz`, `principal_min`); `LIMIT-01`: exact 1/1 |
| `T001_151.lean` | 32 | 5 | `ASSUMP-03` (0/2), `EQ-09` (1/5), `EQ-10` (1/2), `EQ-12` (3/23 — 20 omitted) |
| `T001_152.lean` | 11 | 6 | `CLAIM-01`: 1 omitted (`csFunctional_gauge_periodic`); `EQ-06`: 4 omitted (`csFunctional_gauge_boundary`, `cs_gauge`, `cs_mixedGauge_I`, `matrix_cs_gauge`) |
| **Total** | **96** | **26** | **70 unrecorded links** |

### 3. `extracted` Items Already Carrying `lean_refs` (16 Items)

Across the five `claims.yaml` files (197 total items: 73 `extracted`, 22 `encoded_as_hypothesis`, 6 `defined`, 79 `partially_proved`, 7 `audited`, 10 `extended`), **16** items retain `formalization_status: extracted` despite having `lean_refs`:

- **`Ai:2020ptm` (7):** `#ASSUMP-02` (28), `#ASSUMP-04` (32), `#LIMIT-03` (36), `#LIMIT-04` (27 — touched by `T001-147`), `#LIMIT-06` (30), `#CLAIM-04` (6), `#LIMIT-08` (2).
- **`Ai:2024cnp` (6):** `#LIMIT-05` (47), `#ASSUMP-09` (21), `#LIMIT-08` (10), `#DEF-02` (12), `#DEF-03` (12), `#CLAIM-06` (7).
- **`Ai:2024vfa` (3):** `#LIMIT-04` (24), `#EQ-11` (8), `#CLAIM-02` (29).

The remaining **57** `extracted` items truly have no `lean_refs`: **19** `ASSUMP-*` (`Ai:2020ptm`: 5, `Ai:2022htq`: 1, `Ai:2024cnp`: 5, `Ai:2024vfa`: 6, `Ai:2025quf`: 2), **17** `LIMIT-*` (`Ai:2020ptm`: 3, `Ai:2022htq`: 3, `Ai:2024cnp`: 6, `Ai:2024vfa`: 3, `Ai:2025quf`: 2), and **21** `EQ`/`DEF`/`CLAIM` entries.

---

## T001-146

[Task](../tasks/T001-146.yaml) · [Review `R001-146`](../reviews/R001-146.yaml) · [Fix `F001-146`](../tasks/F001-146.yaml) · [Fix Review `R-F001-146`](../reviews/R-F001-146.yaml)

`T001-146` added 15 Lean links across `Ai:2020ptm` (`#EQ-06`, `#EQ-16`), `Ai:2024cnp` (`#EQ-07`, `#EQ-15`), and `Ai:2025quf` (`#EQ-09`, `#CLAIM-01`), refreshed stale notes, and removed the redundant `rfl` link `T001_126.guarded_eq` from `Ai:2020ptm#EQ-29`. `R001-146` caught six links naming file paths as namespaces and repaired them inline in PR #769. `F001-146` (PR #791) expanded the supporting links and notes (adding 3 `T001_147` links on `EQ-16`, 3 `T001_151` links on `EQ-09`, plus `T001_27`/`SmallVolume`/`SmallVolumeConverse`/`GenFun`/`AuxiliaryPhase` declarations) and was certified by `R-F001-146` (PR #793). Our repository-wide link audit confirms **0 broken file/declaration references** across all five `claims.yaml` files.

**Remaining registry gap.**
- *Unchanged statuses:* `T001-146` and `F001-146` left `#EQ-35`, `#EQ-30`, `#EQ-31`, and `#CLAIM-04` at their existing statuses (`#EQ-35`, `#EQ-30`, `#EQ-31` remain `partially_proved`, justified by the printed spinor / `f_π⁴` / EFT-matching discrepancies; `#CLAIM-04` remains `extracted` despite 6 `lean_refs`). Follow-up task [`T001-153`](../tasks/T001-153.yaml) (`1AW`) reassesses all 16 `extracted` items carrying `lean_refs`.

---

## T001-147

[Hankel asymptotics & tail threshold](../../../LeanHEP/Topics/StrongCP/Extensions/T001_147.lean#L597) · [Witness](../../../LeanHEP/Topics/StrongCP/Audits/R001_147.lean#L1) · [Ai:2020ptm](../literature/Ai_2020ptm/claims.yaml#L2147) · `CPlimits.tex` L1999–2026

Sorry-free (49 theorems/lemmas, 17 defs). Proves the all-order expansion `scaledBessel_expansion` (L597) and polynomial-in-$n^2$ ratio expansion `besselRatio_expansion` (L648) with `O(x^{-(K+1)})` remainder for every fixed $n \in \mathbb{Z}$, $K \in \mathbb{N}$ (explicit `rPoly_zero`–`rPoly_three_eval`, verified numerically at $n=-2$: $r_3(4) = 1/4$). For $x > 0$ and $M > ex$, `tail_lt_printedBound_iff_forall` (L931) proves strict $T < R$ for all admissible $M$ iff $x^2 - (e-1)x \le 1/12$ (numerically $x_{\mathrm{crit}} \approx 1.765483$, $\approx 0.047201$ above $e - 1$), `printedBound_lt_tail_succ` (L1108) proves persistence of $R < T$, and `printedBound_threshold` (L1247) gives a unique transition threshold $M_0 > ex$.

**Partial derivations & gaps.**
- *No fixed-ratio crossing:* The prompt asked to analyze crossings along fixed ratio $M/x = A > e$ as $x$ varies; Lean does not prove existence/uniqueness of a crossing in $x$ (numerically, at $A \approx 3$, $T/R$ crosses $1$ between $x=6, M=18$ ($0.8029$) and $x=7, M=21$ ($1.1062$)).
- *Implicit `M₀(x)` & `T = R` gap:* `printedBound_threshold` gives `∃ M₀` via `Nat.find` with no explicit upper/lower bound or large-$x$ / near-$x_{\mathrm{crit}}$ asymptotic (at $x=2$, $T/R \approx 0.99979$ at $M=42$ and $1.00009$ at $M=43$). Before $M_0$ it only rules out strict `R < T`, leaving equality `T = R` unexcluded.
- *Non-uniformity in $n$:* Error constants and thresholds in `scaledBessel_expansion` / `besselRatio_expansion` depend on both $n$ and $K$; neither growing $n$ (e.g. $n \sim \sqrt{x}$) nor convergence/Borel resummation of the formal series is treated.
- *Missing `ProvenanceRecord`s:* 5 records vs 14 `claims.yaml` links (`LIMIT-04` has 0/2). `Ai:2020ptm#LIMIT-04` remains `extracted` in `REPORT.md`.

**Next.** Follow-up task [`T001-154`](../tasks/T001-154.yaml) (`1AR`): fixed-ratio $M/x = A > e$ crossing in $x$, explicit upper/lower bounds and asymptotics for $M_0(x)$, ruling out (or characterizing) $T = R$ for $M < M_0$, and leading-term / uniform-in-$n$ bounds on `rPoly k`.

---

## T001-148

[Multi-flavour sector sums & densities](../../../LeanHEP/Topics/StrongCP/Extensions/T001_148.lean#L193) · [Witness (`origin/main`)](../../../LeanHEP/Topics/StrongCP/Audits/R001_148.lean#L1) · [Checkpoint log](T001-148.md) · [Ai:2020ptm](../literature/Ai_2020ptm/claims.yaml#L1326) · `CPlimits.tex` L1385–1393, L2176–2187

Sorry-free (66 theorems/lemmas, 19 defs), certified by `R001-148` on `origin/main` (`6cac821`). Covers arbitrary-$N_f$ fixed-sector (`hasSum_sector`, L193) and full sums (`hasSum_sectors`, L207), sum-first densities (`sumFirst_densities`, L555), bilinear centered relative fluctuation (`sumFirst_fluctuation`, L592 — `1/√(|yV|)`), open-RHP ray order-of-limits classification (`cutoff_orders_agree_iff`, L445), and imaginary-axis non-convergence (`axis_cutoff_no_limit`, L682; `axis_cutoff_frequently_no_limit`, L814; `axis_density_frequently_no_limit`, L857).

**Precondition, junk-value & coverage gaps.**
- *`q = 0` convention in axis lemmas:* As witnessed by `R001_148.axis_q_zero_convention`, `axis_shiftSum_error`, `axis_sample`, `axis_limit_at_phase`, and `axis_cutoff_no_limit` omit `q ≠ 0` and hold at `q = 0` via Lean's `0^0 = 1, 0^(d:ℤ) = 0` (`d ≠ 0`); `axis_cutoff_one` (L747) and `axis_cutoff_neg_one` (L758) also omit `q ≠ 0` (their zero-sum hypotheses are unsatisfiable at `q = 0`).
- *Excluded angles & ray restriction:* `tendsto_cutoffDensity_of_ray` requires fixed open-RHP rays `|φ| < π/2` (excluding `ε = 0, π` and variable tilts $ε(V) \to 0$ as in `T001-130`/`T001-138`); `axis_cutoff_frequently_no_limit` proves `∃ᶠ` (not `∀ᶠ`).
- *Observable gaps:* Fluctuation is only computed for particle count `n` (bilinear complex moment, negative real at `u=v=-1` per `R001_148.bilinear_moment_negative_real`), not anti-instanton `n̄`, topological charge `n - n̄` variance, or `(n, n̄)` covariance. `CPlimits.tex` L2182 fixed-sector fluctuation discrepancy remains documented.
- *Missing `ProvenanceRecord`s & disclosure:* 2 records vs 6 `claims.yaml` links. `R001-148` disclosed seeing the one-line commit message of `T001-148` in `git log` prior to Stage 1 (Stage-1 back-translation used a context-isolated subagent).

**Next.** Follow-up task [`T001-155`](../tasks/T001-155.yaml) (`1AS`): add explicit `q ≠ 0` guards (or clean corollary wrappers), treat `n̄`, `n - n̄`, and `(n, n̄)` covariance, classify `ε = 0, π` and variable-tilt densities along `w = ix e^{-iε(x)}`, and record the exact `L2182` finite-volume discrepancy alongside `T001-100`.

---

## T001-149

[Direct recurrence & Taylor reconstruction](../../../LeanHEP/Topics/StrongCP/Extensions/T001_149.lean#L150) · [Witness](../../../LeanHEP/Topics/StrongCP/Audits/R001_149.lean#L1) · [Ai:2020ptm](../literature/Ai_2020ptm/claims.yaml#L1817) · `CPlimits.tex` L1805–1854

Sorry-free (27 theorems/lemmas, 6 defs). Derives the coordinate recurrence directly from `SubvolumeConvolution` + `BoundedSlopes` (`derivative_of_bounded_slopes`, L150; `generator_iff`, L214), covers `WeakAnsatz` (`neutral`, L261) and signed complex variants (`signed`, L279), smoothness (`smooth_on`, L300), Taylor reconstruction for normalized real symmetric weights (`reconstruction`, L416), `zero_rate` (L434), and smooth flat-perturbation non-uniqueness (`recurrence_alone`, L495). `spike_fails` (L516) and `bounds_differ` (L525) separate the domination hypotheses without convolution.

**Partial derivations & gaps.**
- *Major informal proof left in module header:* `T001_149.lean` L35–57 contains an **unformalized** proof sketch (via Fejér kernels, continuous logarithm, and Fourier uniqueness) claiming that complex `ℓ¹(ℤ)` convolution semigroups with unit initial mass and right derivative `A ∈ ℓ¹(ℤ)` automatically satisfy `G_t = exp(tP)` and admit a summable slope majorant of `ℓ¹` norm `≤ exp(‖A‖₁) - 1`. This directly answers prompt item (1) ("Test whether `SlopeDominated` can be weakened") **only informally**, as flagged by `R001-149`.
- *Incomplete hypothesis separation:* `bounds_differ` separates `BoundedSlopes` from a common summable majorant for unrestricted families without imposing `SubvolumeConvolution`; `spike_fails` violates convolution at `t = 1, 1`. No counterexample is given inside `SubvolumeConvolution`.
- *Reconstruction scope:* `ray_taylor` and `reconstruction` cover only the normalized **real symmetric** ansatz (`f_1(0)` real); neither the `WeakAnsatz` (`e^{ct} I_d(2bt)`) nor the signed complex ansatz (`f_1(0) ≠ f_{-1}(0)`) has a formalized Taylor reconstruction theorem.
- *Missing `ProvenanceRecord`s:* **2** records vs **19** `claims.yaml` links (`ASSUMP-05`, `ASSUMP-06`, and `ASSUMP-07` have **0** `ProvenanceRecord`s each).

**Next.** Follow-up task [`T001-156`](../tasks/T001-156.yaml) (`1AT`): formalize the complex `ℓ¹(ℤ)` automatic-domination theorem (`G_t = exp(tP)` and `∑' j, |g_j(h) - g_j(0)|/h ≤ exp(‖A‖₁) - 1` for `0 < h ≤ 1`), extend Taylor reconstruction to `WeakAnsatz` and signed complex weights, and test whether `BoundedSlopes` and `SlopeDominated` coincide under `SubvolumeConvolution`.

---

## T001-150

[Finite-coupling charged-pion `Re K`](../../../LeanHEP/Topics/StrongCP/Extensions/T001_150.lean#L252) · [Witness](../../../LeanHEP/Topics/StrongCP/Audits/R001_150.lean#L1) · [Ai:2025quf](../literature/Ai_2025quf/claims.yaml#L271) · `clearingcomment.tex` L200–217

Sorry-free (29 theorems/lemmas, 10 defs). Proves `K_eq_Kang` (L38), the `4π`-difference lift invariance `K_lattice` (L54), exact vanishing criterion `K_all_min_zero_iff` (L320) at global minima where `cos((u-v)/4) ≠ 0`, `singular_lift` (L332), `pi_boundary_min` (L345), Lipschitz `Kstar_lipschitz` (L496), principal-window error bounds `K_min_error` (L674) / `K_min_error_linear` (L696) / `K_min_near_pi` (L750), and the `U₀ e^{iP}` phase comparison `scalar_offDiag_right` (L797).

**Precondition, junk-value & coverage gaps.**
- *2D boundary layer omitted:* The prompt requested quantifying the `Re K` error *"inside the 2D boundary layer of `T001-142`"* (`(E_n, D_n)` scaling as `b_n → a, s_n → π, c_n → ∞`). Lean only gives the uniform `O(min(a,b)/c)` bound `K_min_error_linear` and `K_min_near_pi` (`|K + a| ≤ |b-a|/2 + (a+b)(π-s) + (a+b)δ`), without classifying where `Re K` converges to `K*(s)` vs `-a` vs `-(a+b)/2` along the 2D layer.
- *Window & coupling restrictions:* `principal_min`, `K_min_error`, and `K_min_near_pi` require `c > min(a,b)`, `s ∈ [0, π]`, `u, v ∈ (-π, π]`, and `sin u ≥ 0`. As witnessed by `R001_150.antipodal_lifts` (`a=1, b=2, s=π, c ≥ 2`), `(π, 0)` gives `-3/2` while the mirror minimum `(-π, 0)` gives `+3/2`, differing from `K*(π)` by `3`! Neither `c ≤ min(a,b)` nor `s ∈ (-π, 0)` is covered.
- *Totalized division at `A + B = 0`:* In `scalar_offDiag_right` / `dXR`, `A + B = 0` (`φ₁ - φ₂ ≡ 2π mod 4π`) produces `0` via Lean's `a/0 = 0`, giving no limiting or invertibility statement.
- *Missing `ProvenanceRecord`s:* 6 records vs 14 `claims.yaml` links (`CLAIM-01`: 4/8, `EQ-06`: 1/5, `LIMIT-01`: exact 1/1).

**Next.** Follow-up task [`T001-157`](../tasks/T001-157.yaml) (`1AU`): extend `Re K` error classification to the full 2D `(E_n, D_n)` boundary layer of `T001-142`, cover `s ∈ (-π, π]` and mirror minima (including sign flips of `K` under `u → u + 2π`), analyze `c ≤ min(a,b)`, and explicitly state the `cos((φ₁-φ₂)/4) ≠ 0` pole condition for `U = U₀ e^{iP}`.

---

## T001-151

[Full $N_f$-flavour auxiliary-field & mass potential](../../../LeanHEP/Topics/StrongCP/Extensions/T001_151.lean#L99) · [Witness](../../../LeanHEP/Topics/StrongCP/Audits/R001_151.lean#L1) · [Ai:2025quf](../literature/Ai_2025quf/claims.yaml#L271) · `clearingcomment.tex` L222–249

Sorry-free (78 theorems/lemmas, 23 defs). Eliminates `q` at `stationary_q` (L99), matches couplings (`coupling`, L125), proves `covariant_iff` (L156 — invariance for all `r, q` iff `s = +1` when `n ≥ 1`), kinetic normalization & equal-mass singlet mass squared `2Bm + n a/N_c` (`physical_mass`, L243), global existence & `2π`-periodicity (`energy_period`, L360), `E''(0) = χ` (`relaxed`, L595), and `n = 3` `t = π` cusp thresholds (`quadratic_at_pi`, L924; `cosine_at_pi`, L940; `different_corners`, L963 — at `A=(1,1,1), C=1/4`, `χ = 1/7`, `C ≤ 2χ` holds while `A_i ≤ 2χ` fails, giving a quadratic kink with numerical slopes `±0.442015` and jump `≈ -0.884030`).

**Precondition, junk-value & coverage gaps.**
- *`t = π` cusp thresholds restricted to `n = 3`:* `quadratic_at_pi` and `cosine_at_pi` are proved only for `Fin 3`, not general `n ≥ 1` (the natural conjecture `∃ i, A_i ≤ 2χ` for quadratic and `C ≤ 2χ ∨ ∃ i, A_i ≤ 2χ` for cosine matches `n=1` and `n=2` `T001-116`). `corner` (L953) proves existence of `r < 0` with one-sided slopes `±r`, without computing the kink size `-2r` in closed form or in terms of `A_i, C`.
- *Hessian & `stationary_q` weak spots:* As flagged by `R001-151`, `equal_mode` (L253) only asserts `i`-independence of `A_i + nC` (witness `R001_151.eigen_link` adds the directional derivative), and no full Hessian spectrum / positive-definiteness criterion is proved for general unequal `A_i`. `stationary_q` does not state `q` is a global minimizer/maximizer (requires `D > 0` vs `D < 0`).
- *Potential vs minimized-energy error:* `error_bound` (L131) bounds the **pointwise** potential difference `|V_cos + C - V_quad| ≤ |C|·|t - ∑x_i|⁴·(5/96)` for `|t - ∑x_i| ≤ 1` (using Mathlib's loose `5/96` instead of `1/24`), not the minimized-energy difference `|E_cos(t) + C - E_quad(t)|`, minimizer shift, or `E''(t)` difference away from `t = 0`.
- *Junk value at `C < 0`:* `R001_151.negative_strength_junk` witnesses that `energy false A C t = 0` for `n ≥ 1, C < 0` via `sInf`'s unbounded-below default `0`.
- *Missing `ProvenanceRecord`s & disclosure:* **5** records vs **32** `claims.yaml` links (`ASSUMP-03`: 0/2, `EQ-09`: 1/5, `EQ-12`: 3/23). `R001-151` disclosed having read parts of `T001-151` (summary, `EQ-09` notes, some signatures) before Stage 1; the Stage-1 back-translation came from a context-isolated subagent.

**Next.** Follow-up task [`T001-158`](../tasks/T001-158.yaml) (`1AV`): prove general-$N_f$ `t = π` cusp criteria for `energy false` and `energy true`, compute closed-form kink sizes, prove full Hessian positive-definiteness / eigenvalue bounds for unequal `A_i` (and `D > 0` minimality of `stationary_q`), sharpen `error_bound` to `1/24`, and bound `|E_cos(t) + C - E_quad(t)|` and `|x_cos(t) - x_quad(t)|`.

---

## T001-152

[General CS transgression & periodic `SU(2)` maps](../../../LeanHEP/Topics/StrongCP/Extensions/T001_152.lean#L443) · [Witness](../../../LeanHEP/Topics/StrongCP/Audits/R001_152.lean#L1) · [Ai:2024vfa](../literature/Ai_2024vfa/claims.yaml#L245) · `torus.tex` L194–195, L204, L239–260, L373–389

Sorry-free (97 theorems/lemmas, 39 defs). Generalizes the pointwise Chern–Simons gauge-shift identity to complete normed unital `ℂ`-algebras with cyclic trace (`cs_gauge_consistent`, L443) and `N × N` complex matrices (`matrix_cs_gauge`, L778), characterizes the mixed-rule error (`cs_mixedGauge_I`, L519; witnessed at `-16` in `R001_152.mixed_term`), proves box-boundary and periodic winding additivity (`winding_mul_boundary`, L663; `winding_mul`, L741) and CS shift (`csFunctional_gauge_periodic`, L753), and constructs explicit smooth periodic `SU(2)` maps `U_k = gMap k * hMap` with `winding_Uk k = k` (L1414) and `csFunctional_shift_Uk` (L1428).

**Partial derivations & gaps.**
- *Periodic, not boundary-constant:* The prompt requested maps `U_k` *"constant on the boundary of `[0,1]^3`"*. Instead, `U_k` is periodic (`Periodic3`, L1006) and takes both `I` at `(0,0,0)` and `-I` at `(0,0,1/2)` (witnessed by `R001_152.edge_values`).
- *`SU(2)` only for explicit maps:* While `matrix_cs_gauge` holds for every `N`, `winding_Uk` and `csFunctional_shift_Uk` are built only for `2 × 2` matrices (`SU(2)`); block-diagonal embedding `U_k ⊕ I_{N-2} ∈ SU(N)` (`N ≥ 3`) is not stated (nor is a non-Abelian `SU(3)` check).
- *No general winding integrality:* As noted by `R001-152`, `winding_Uk` exhibits every integer `k ∈ ℤ` without proving `W[U] ∈ ℤ` for arbitrary smooth periodic `U : ℝ³ → SU(2)` (or `SU(N)`), nor classifying homotopy classes `[T³, SU(2)] ≅ ℤ`.
- *Missing non-periodic boundary counterexample & `ProvenanceRecord`s:* No Lean witness exhibits a nonzero boundary flux term `∫ Λ(Y₁, Z₂) ≠ 0` (or `∫ Λ(A, Z) ≠ 0`) breaking naive additivity/shift on `[0,1]³`. 6 `ProvenanceRecord`s vs 11 `claims.yaml` links.

**Next.** Follow-up task [`T001-159`](../tasks/T001-159.yaml) (`2AI`): construct explicit smooth `U_k` equal to `I` on all of `∂[0,1]³`, embed `U_k` into `SU(N)` (`N ≥ 3`) to verify `W[U_k ⊕ I_{N-2}] = k` and `csFunctional_shift` for `N × N` periodic `A`, exhibit explicit nonzero boundary-flux witnesses for `winding_mul_boundary` / `csFunctional_gauge_boundary`, and evaluate `W[U] ∈ ℤ` via a degree/local-regular-value theorem or homotopy invariance lemma on `T³ → SU(2)`.

---

## Audit checks

- Scanned all 6 Wave 15 Extension files (`T001_147.lean`–`T001_152.lean`) and 6 Audit files (`R001_147.lean`–`R001_152.lean`): **0** `sorry`/`admit`, **0** global `axiom`s.
- Verified all **96** Wave 15 `declaration:` entries in `claims.yaml` exist in their target Lean files (**0** missing), and verified **0** broken file/declaration refs across all five `claims.yaml` files (confirming `R001-146` and `F001-146` / `R-F001-146`).
- Audited `ProvenanceRecord` vs `claims.yaml` parity across all 6 Extension files (**26** records vs **96** links at `74c2a3d`).
- Audited `formalization_status` across all 197 registry entries in Topic 001 (flagging **16** `extracted` items carrying `lean_refs`, and confirming true unlinked counts of **19 `ASSUMP-*`** and **17 `LIMIT-*`**).
- Checked `REPORT.md` at `74c2a3d` (`2026-12-26T09:01:31Z`, `0 / 0 / 0 / 356` micro-tasks).
- Independently checked key numerical boundaries in Python stdlib: `T001-147` (`x_crit ≈ 1.7654832578`, `x=2` crossing `M=42 → 0.99979220` to `M=43 → 1.00008501`, fixed-ratio `M ≈ 3x` crossing `x=6 → 0.80289320` to `x=7 → 1.10618211`, `r_3(4) = 0.25`) and `T001-151` (`A=(1,1,1), C=1/4`: `χ = 1/7`, `C = 0.25 ≤ 2/7`, quadratic kink `x_π ≈ 0.45784399`, `dE/dt(π^±) ≈ ∓0.44201517`, jump `≈ -0.88403035`).
