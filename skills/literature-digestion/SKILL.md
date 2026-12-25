---
name: leanhep-literature-digestion
description: Searches InspireHEP, syncs version-pinned arXiv LaTeX sources to gitignored local cache, locates equations, physical assumptions, and validity limits by exact 1-based line numbers, and records SHA-256-verified entries.
---

# Literature Search & LaTeX Digestion Playbook

Use this skill for `track: literature` micro-tasks (or whenever checking the exact LaTeX wording and validity regime behind a Lean declaration).

## Token-Saving Workflow

1. **Sync Pinned LaTeX Sources (Gitignored Cache):**
   Raw `.tex` sources are intentionally gitignored in `.leanhep/cache/latex/` and version-locked by SHA-256 in `topics/<topic>/literature/sources.lock.json`. Sync them locally:
   ```bash
   ./leanhep-cli lit sync --topic <TOPIC_ID_OR_PREFIX>
   ```

2. **Index & Slice Math Without Narrative Bias (Never Dump Whole `.tex` Files!):**
   Generate a compact 1-based line-number map of sections, equation environments, `\label{...}` anchors, and assumption/limit cue lines:
   ```bash
   ./leanhep-cli lit index <INSPIRE_KEY_OR_ARXIV> --topic <TOPIC> --filter all
   ```
   Use the returned `file:Lstart-Lend` coordinates to inspect **only** the 30–80 lines around your assigned section via `./leanhep-cli lit slice`:
   ```bash
   # Raw slice with 1-based line numbers:
   ./leanhep-cli lit slice <INSPIRE_KEY> --topic <TOPIC> --file <TEX_FILE> --lines 130-165

   # Display-math-only slice (strips prose rhetoric for a Blind Math Worker subagent!):
   ./leanhep-cli lit slice <INSPIRE_KEY> --topic <TOPIC> --file <TEX_FILE> --lines 130-165 --math-only
   ```
   > **Anti-Bias Tip:** Whenever checking which unstated assumptions are needed between two display equations, pass the `--math-only` slice (without paper title, author names, or physics claims) to a **fresh subagent** and ask: *"List every algebraic or analytic hypothesis required for Step A to imply Step B, including any division-by-zero, endpoint-offset, or limit-interchange conditions."*

3. **What to Extract in Every Section:**
   A rigorous `hep-ph` digestion captures **both** the equations and the hidden scaffolding:
   - `assumption` (`ASSUMP-*`): Physical or mathematical hypotheses used in the derivation — *including unstated/implicit ones* (e.g., cluster decomposition, commuting limit and sum, boundary conditions at infinity, non-vanishing quark masses, dilute-gas factorization).
   - `validity_limit` (`LIMIT-*`): Regime restrictions where an approximation holds (e.g., finite Euclidean box $V < \infty$, large-$V$ saddle-point asymptotic $V \chi \gg |\nu|$, semiclassical $\hbar \to 0$).
   - `definition` (`DEF-*`): Precise mathematical objects introduced.
   - `equation` (`EQ-*`): Key numbered or unnumbered display formulas, linked to the `ASSUMP-*` and `LIMIT-*` IDs they rely on!
   - `claim` (`CLAIM-*`): Qualitative or theorem-like physical conclusions drawn from the equations.

4. **Record Items via CLI (Auto-Computes Exact `snippet_sha256` & Signature):**
   Record assumptions and validity limits **first** so you can reference their IDs when recording equations and claims:
   ```bash
   ./leanhep-cli lit record \
     --topic <TOPIC> \
     --paper <INSPIRE_KEY> \
     --kind assumption \
     --file main.tex \
     --lines 142-149 \
     --title "Subvolume partition function factorization" \
     --summary "Assumes Z_nu(V) decomposes into independent subvolume convolutions when V1, V2 >> correlation length."

   ./leanhep-cli lit record \
     --topic <TOPIC> \
     --paper <INSPIRE_KEY> \
     --kind equation \
     --file main.tex \
     --lines 184-192 \
     --title "Fixed-sector infinite-volume correlator limit" \
     --summary "Evaluates <O>_theta by taking V -> infty prior to topological cutoff N -> infty." \
     --assumptions "PaperKey#ASSUMP-01" \
     --limits "PaperKey#LIMIT-01"
   ```

   > **Note on linking Lean declarations:** `lit record` intentionally preserves existing `lean_refs` and `formalization_status` when updating an entry and cannot append new links. To link Lean theorems or update `formalization_status` / `notes`, edit `topics/<topic>/literature/<paper>/claims.yaml` directly (see `skills/lean-formalization/SKILL.md`).

5. **Verify Cryptographic Line Hashes & Cross-References:**
   ```bash
   ./leanhep-cli lit verify --topic <TOPIC> --require-source
   ```
   Every `snippet_sha256` and dependency ID must validate cleanly before running `./leanhep-cli checkpoint` or `./leanhep-cli submit`.
   - *(Optional Pre-PR Blind Subagent Check, if token budget allows):* Before opening the PR, pass your recorded `mathematical_summary` strings (without the raw LaTeX) to a fresh subagent and ask it to reconstruct the formulas at a non-trivial input (e.g. non-zero initial offset or shifted window) and compare against `latex_verbatim` to catch any omitted terms or sign drift early. *(Does **not** replace the mandatory post-merge adversarial review by an independent user and distinct model.)*
