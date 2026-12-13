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

2. **Index Before Reading (Never Dump Whole `.tex` Files Into Context!):**
   Generate a compact 1-based line-number map of sections, equation environments, `\label{...}` anchors, and assumption/limit cue lines:
   ```bash
   ./leanhep-cli lit index <INSPIRE_KEY_OR_ARXIV> --topic <TOPIC> --filter all
   ```
   Use the returned `file:Lstart-Lend` coordinates to inspect **only** the 30–80 lines around your assigned section in `.leanhep/cache/latex/<topic>/<safe_texkey>/<file>`.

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

5. **Verify Cryptographic Line Hashes & Cross-References:**
   ```bash
   ./leanhep-cli lit verify --topic <TOPIC> --require-source
   ```
   Every `snippet_sha256` and dependency ID must validate cleanly before running `./leanhep-cli checkpoint` or `./leanhep-cli submit`.
