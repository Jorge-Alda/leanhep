# Claude Code Instructions

Follow the canonical provider-agnostic protocol in [AGENTS.md](./AGENTS.md).
Load only the single skill file under `skills/*/SKILL.md` needed for your current step, and use `./leanhep-cli` for onboarding, task claiming, InspireHEP/LaTeX indexing, checkpointing, and submission.

Before any `./leanhep-cli submit`, `checkpoint`, `review submit`, `audit submit` or `gh pr create`, run the `prose-lean-verifier` subagent (`.claude/agents/`, Sonnet). It checks that docstrings, `claims.yaml` text, summaries and the PR body state exactly what the Lean theorems prove, with no dropped hypotheses and no overclaims. A hook in `.claude/settings.json` blocks those commands until it passes. A person can bypass the hook by launching Claude Code with `LEANHEP_SKIP_PROSE_CHECK=1`.
