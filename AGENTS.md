# AGENTS.md — Advisory Context for AI Coding Assistants

Pointer file. Canonical sources win on any disagreement.

## What this repository is

`tessera` — Formal verification and hardware specification substrate in Sail, Rocq (Coq), and Iris. Anchors the Oberon-Class Full-Stack Constellation with verified inverted page table MMU extensions (Ajiro/Kusabi/Kasen-42), K1.5 capability transport models, and device DMA coherence proofs.

## Read first, in this order

1. [`doc/riscv-custom-mmu-extension.md`](doc/riscv-custom-mmu-extension.md) — Custom MMU extension architecture, 256 B morsel grain, and inverted page table design.
2. [`doc/DESIGN-REVIEW.md`](doc/DESIGN-REVIEW.md) — Cross-project architecture review and system integration.
3. [`doc/machine-model-reference.md`](doc/machine-model-reference.md) — Hardware model specifications and memory invariants.
4. [`doc/proof-obligations.md`](doc/proof-obligations.md) — Formal verification roadmap and axiom-free trust line.

## Subdivided operational rules (`.agents/rules/`)

To conserve context tokens and prevent attention degradation, operational guidance is subdivided into modular rules loaded on demand:

- [`.agents/rules/commit-attribution.md`](.agents/rules/commit-attribution.md) — Linux kernel RFC 2822 trailer format (`Assisted-by:`), DCO boundaries.
- [`.agents/rules/code-navigation.md`](.agents/rules/code-navigation.md) — Token-saving funnel (`./tags` symbol jump, targeted slice viewing).
- [`.agents/rules/compiler-verification.md`](.agents/rules/compiler-verification.md) — Formal verification execution via `hardware/rocq/build.sh`.
- [`.agents/rules/documentation-precedence.md`](.agents/rules/documentation-precedence.md) — Precedence rule ("code/proof wins at runtime; notes corrected regardless").
- [`.agents/rules/kioku-context.md`](.agents/rules/kioku-context.md) — Durable memory, context offloading loop (`kioku-remember`), and compaction cadence.
- [`.agents/rules/task-execution.md`](.agents/rules/task-execution.md) — Yamaarashi runner invariants, `executor: auto` preference, and zero-polling discipline.

## Subdivided operational skills (`.agents/skills/`)

- [`.agents/skills/code-navigation/SKILL.md`](.agents/skills/code-navigation/SKILL.md) — Fast, token-efficient code navigation using tags, ripgrep, and ast-grep.
- [`.agents/skills/contextful/SKILL.md`](.agents/skills/contextful/SKILL.md) — Query project context packs, local FTS5 BM25 search.
- [`.agents/skills/kioku/SKILL.md`](.agents/skills/kioku/SKILL.md) — Durable agent memory and hybrid recall via shinzui kioku.
- [`.agents/skills/ponytail/SKILL.md`](.agents/skills/ponytail/SKILL.md) — Minimalist / YAGNI / lazy-mode coding.
- [`.agents/skills/shikumi/SKILL.md`](.agents/skills/shikumi/SKILL.md) — Typed language-model programs & hierarchical tracing.
- [`.agents/skills/tricorder/SKILL.md`](.agents/skills/tricorder/SKILL.md) — Continuous build status and zero-log diagnostics.
- [`.agents/skills/yamaarashi/SKILL.md`](.agents/skills/yamaarashi/SKILL.md) — Autonomous task packet runner and ASCII Kanban board projection.

## Operational advisories

1. **Design and formal specs are load-bearing.** Any modification to hardware specs or proofs must maintain axiom-free verification in Rocq.
2. **Commits:** Descriptive-imperative subject under 72 chars, body explains why, HEREDOC style. AI attribution uses git trailers:
   `Assisted-by: Antigravity (Google DeepMind / Gemini 3.8 Flash)` (or appropriate engine). Never `Co-authored-by:` or `Signed-off-by:` for AI tools.
3. **Toolchain:** Rocq 9.2, Sail, Iris / stdpp via OPAM.
