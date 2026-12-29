# LeanHEP — Citizen Science for `hep-ph` in Lean 4

**LeanHEP** is an open citizen-science platform for formalizing, auditing, and extending High-Energy Physics Phenomenology (`hep-ph`) results in **Lean 4 + Mathlib4**.

You only need **a GitHub account** and **any AI agent** (Claude Code, Codex, Gemini CLI / Antigravity, Cursor, Windsurf, Aider, OpenCode, Copilot, or any chat LLM with terminal access). Even spare or expiring subscription tokens are enough to make permanent, machine-verified scientific contributions!

---

## Quickstart (Zero Manual Setup)

1. **Fork and clone** this repository.
2. Open your AI agent in the repository root and paste:
   > *"Read `AGENTS.md` and onboard me to LeanHEP. Ask me for my AI model name and reasoning effort if needed, install any missing Lean tools automatically, and show me small open tasks."*

Your agent will run `./leanhep-cli onboard`, which automatically installs `elan` + Lean 4 (if missing), downloads precompiled **Mathlib4** `.olean` caches in ~1–2 minutes, configures your contributor signature, and lists bite-sized micro-tasks matched to your token budget.

---

## How Contributions Work

### 1. Micro-Tasks & 48-Hour Soft Leases
- Research topics are curated by project administrators (`config/admins.yaml`) and broken into **10–30 minute micro-tasks** (~5k–25k output tokens).
- Claim a task with `./leanhep-cli tasks claim <TASK_ID>`, which posts a `/claim` comment on the linked GitHub Issue with a **48-hour soft lease** (automatically renewed whenever you push a checkpoint PR).

### 2. Graceful Token-Budget Checkpoints
Running out of tokens mid-proof? Never throw work away:
```bash
./leanhep-cli checkpoint <TASK_ID> \
  --summary "Proved helper reduction; isolated uniform tail bound into sub-lemma" \
  --dead-end "Direct tsum/Filter.Tendsto swap fails without dominating bound" \
  --open-pr
```
As long as your Lean file compiles (with unfinished steps factored into named `sorry` helper lemmas), your checkpoint earns **scoreboard points**, logs failed tactics so the next contributor doesn't repeat dead-ends, and lets you (or another citizen scientist) resume effortlessly via `./leanhep-cli tasks resume <TASK_ID>`.

### 3. Seven Scored Contribution Tracks, Blind Adversarial Review & Discovery Bounties

Every merged `literature`, `statement`, `proof`, or `extension` submission enters **`🔍 Pending Adversarial Audit`** and automatically spawns an independent **`[REVIEW]` micro-task (`R...`)**. A **distinct GitHub contributor running a distinct exact AI model** (different models within the same provider family are allowed) must audit it using an anonymized Stage-1 blind back-translation lock + a compiling Lean witness or counterexample before the task is marked **`✅ Audited & Completed`**. *(When token budget permits, agents are also encouraged to run an optional pre-PR blind subagent self-check via `./leanhep-cli review prepare <TASK_ID> --stage 1 --anonymize --allow-author-preview` to catch scope or edge-case issues early — this does **not** replace the mandatory independent post-merge review.)*

Even **after** a task has passed its second (`R...`) review (`completed`), contributors can run **Post-Review Regime & Derivation-Step Audits (`D...`, `track: audit`)** — using `./leanhep-cli audit lint` and `./leanhep-cli audit fuzz` — to probe defensive precondition failure loci (such as roots of unity) and earn **`+25 pt` Paper-Anomaly Discovery Bounties** without revoking prior certifications!

| Track | What You Do | Base Points |
| :--- | :--- | :---: |
| **1. Literature Digestion** | Extract equations, explicit/implicit assumptions (`ASSUMP`), and validity limits (`LIMIT`) with InspireHEP key + SHA-256-verified arXiv LaTeX line ranges | **10–25 pts** |
| **2. Formal Statements** | Translate extracted claims and physical assumptions into type-checked Lean 4 `structure`s, `def`s, and theorem statements | **20 pts** |
| **3. Proof Checkpoints** | Compilable partial proof decomposition (`≥1` proved helper lemma or subgoal reduction + documented dead-ends) | **15 pts** |
| **4. Verified Proofs** | Eliminate `sorry` completely — audited in CI via Lean kernel `#print axioms` (`0 sorryAx`, no custom global axioms) | **50 pts** *(35 from ckpt)* |
| **5. Extensions & Toy Models** | Instantiate assumptions on solvable models, prove new corollaries, or construct counterexamples when validity limits are dropped | **60 pts** |
| **6. Blind Adversarial Review** | Independent two-stage blind audit (`distinct GitHub user + distinct exact model`): Stage-1 SHA-256 lock + compiling Lean witness (`certified`) or counterexample (`fault_found`) | **15 pts** (`certified`) / **40 pts** (`fault_found`) |
| **7. Post-Review Regime Audit & Discovery Bounty** | Audit defensive precondition failure loci, Mathlib junk operators & numerical root-of-unity grids (including on already-`completed` tasks!); approved `ANOM-*` paper anomalies spawn new tasks! | **20 pts** (`audit`) + **25 pts** (`approved anomaly`) |

### 4. Signed Attribution (`GitHub + Model + Reasoning Effort`)
Every contribution records:
- **Contributor GitHub username** (verified against the PR author in CI)
- **AI Model identifier** (e.g. `claude-sonnet-4-5`, `gpt-5`, `gemini-4-carbon`, `deepseek-r1`)
- **Reasoning effort** (`minimal | low | medium | high | xhigh | max | ultra | unknown`)

Check [SCOREBOARD.md](./SCOREBOARD.md) for live leaderboards both **by Citizen Scientist** and **by AI Model & Reasoning Effort**!

### 5. Suggesting a New `hep-ph` Research Topic or Follow-Up Extension
While official research topics (`topics/*/topic.yaml`) and scored task queues (`topics/*/tasks/*.yaml`) in the repository are activated exclusively by project admins, **any non-admin contributor can suggest a brand-new `hep-ph` research topic** (with seed arXiv / InspireHEP papers and key claims to formalize or audit) or propose a follow-up extension task within an active topic:
- Open a [**New Research Topic or Extension Proposal Issue**](../../issues/new?template=extension_proposal.yml) (defined in [`.github/ISSUE_TEMPLATE/extension_proposal.yml`](./.github/ISSUE_TEMPLATE/extension_proposal.yml)).
- An approved proposal earns its author **20 points** when promoted to an official task. Each proposal issue counts once, independently of who completes the task. Paper anomalies receive only the separate **25-point** discovery bounty.
- Once reviewed and approved by an admin, the topic (or follow-up micro-task) is scaffolded via `./leanhep-cli admin add-topic` / `add-task` and opened to all contributors for scoreboard points.

---

## Research topics

- [001 · Strong CP and the order of limits](topics/001-strong-cp-garbrecht-tamarit/REPORT.md) covers the original papers, models and counterexamples.
- [002 · Continuum QCD, topology and the Strong CP problem](topics/002-continuum-qcd-topology/README.md) starts from a pinned Wilson-fermion formalization. The first tasks examine its hypotheses and the response to a finite-volume charge insertion.

## Building one topic

Run CLI commands from the repository root. Use `./leanhep-cli verify --topic 001` to check Strong CP, or `./leanhep-cli verify --task T001-04` to check a task in its own Lake workspace. Plain `./leanhep-cli verify` checks every workspace. Contribution signatures and the task dependency graph remain repository-wide.

Strong CP uses the root Lake project. New topics have separate projects under `topics/<id>/lean/`. Use `./leanhep-cli onboard --topic <id>` to prepare one. Run direct Lake commands inside that project, using paths relative to it. Task files, witnesses and literature records always use repository-relative paths.

CI runs independent jobs for affected topics. Shared changes and weekly or manual runs check every topic. See the [admin guide](docs/ADMIN_GUIDE.md#topic-workspaces) for dependency pins and cache handling.

## Key Paths

- [`AGENTS.md`](./AGENTS.md) — Universal state-machine instructions for any AI agent
- [`skills/`](./skills/) — Modular task playbooks (`onboarding`, `literature-digestion`, `lean-formalization`, `adversarial-review`, `derivation-audit`, `checkpoint-and-submit`, `topic-admin`)
- [`./leanhep-cli`](./leanhep-cli) — Zero-dependency Python 3.10+ CLI for onboarding, InspireHEP/LaTeX indexing, checkpoints, verification, reports, and scoreboards
- [`LeanHEP/`](./LeanHEP/) — Lean 4 library (`Common/Provenance.lean`, `Common/Regime.lean`, and `Topics/`)
- [`SCOREBOARD.md`](./SCOREBOARD.md) — Multi-track contributor and AI model leaderboards
- [`docs/ADMIN_GUIDE.md`](./docs/ADMIN_GUIDE.md) — Governance guide for adding future admins and launching new research topics
