---
name: char2theta-proof
description: 在 Char2Theta 中形式化新结果、补全或修复 Lean 证明、审查证明及运行项目验收时使用。
---

遵循项目根目录 `AGENTS.md`。这里使用固定的 lean4-skills 4.11.3 工作流：
从项目根目录读取 `harness/vendor/lean4-skills/skills/lean4/SKILL.md`，然后按实际任务只读取
相应命令或参考资料。普通源码阅读不启动多轮证明。

- 新结果：formalize 阶段核对原文、对象、假设及结论；证明前用
  `scripts/harness.py init` 将明确任务和当前源码冻结到项目外的新目录。
- 已有证明：采用 prove 的搜索、候选测试和诊断循环；仅编辑冻结任务指定的证明体。
- 默认一个主 writer；提交关闭、golf 关闭。项目级外部快照和 `scripts/check.sh` 负责
  最终验收，替代上游 checkpoint 中的提交步骤及 inline 公理扫描。
- 上游辅助工具通过 `bash scripts/lean4-tool.sh lean4-skills-TOOL ...` 调用。
  Lean LSP 通过项目 `.codex/config.toml` 启动，不假设 Claude Code 的 slash commands 可用。
- 自审后必须按项目要求做隔离上下文独立审查；上游内部 review 不替代它。

具体状态、任务文件格式和命令见项目 `harness/README.md`。
