# 独立审查记录

2026-12-17。隔离上下文审查者 `constituents_review`。裁决 **PASS**。对象为 `ramified-constituents` v2 和 `delivery-final` 的运行 `20261217-041246-b228c3f5`。本页由主编写者根据独立审查结论记录。

## 结论与复核

- 对照[专著](../../Char2Theta_monograph_68p.pdf)第 6、21–23 页。[原格上的子表示](../../../Char2Theta/Section3/RamifiedConstituents.lean)来自实际 `tauL` 对有理整数 2 所定同余原像的限制。底层空间逐个等于原来的 $V_\ell$。中心位移的交换性给出稳定性。到不可约块的非零交织投影由等维性成为同构。不同标签可由同一原像中提升的中心位移区分。没有增加原文正秩条件以外的额外数学限制。
- 独立运行 `lake env lean -DwarningAsError=true --stdin`，以首份冻结谓词经 `Kernel.isDefEqGuarded` 对照最终五个定理的类型，五项均通过。核对 v2 采纳的 0/5 到 5/5 各检查点及已证前缀。证明验收 `20261217-040250-7d1773ab` 为 **VERIFIED**。
- 核对两个第四章模块的精简及原公开类型。历史 139 个原文用例的 55,863 字节全部保留。[新增用例](../../../harness/SourceContracts.lean#L1100)直接展开子表示及等价关系。原全项目清单 1,552 项的导出记录逐项不变，增加 108 项。
- 任务登记中曾以 `multiplicity` 文件名指代任务，同时 `schwartz-intertwiner` 缺少登记。已改用 `chapter3-orders-decomposition` 并补全已有任务，独立复核确认所有依赖均可解析。
- 审查者核对了活动交付基线和完整回执。未开放可编辑证明体，候选输入与快照相同，五个阶段退出码均为 0。35 个模块、1,660 项公开目标、143 个原文用例，审计 3,569 个声明，只使用 `propext`、`Classical.choice`、`Quot.sound`。

## 范围与说明

[路线图](../monograph-roadmap/ROADMAP.md)第 23、32 行保留了扩展前 26 个模块和当时尚待构造的具名空间的计划表述。现行数量及实际覆盖以[当前覆盖表](../global-review/COVERAGE.md)和[本轮记录](STATUS.md)为准。此项为低优先级文字说明，不影响数学结论。

独立审查读取已归档的完整验收并另行核对了内核类型。范围不包括重新运行写入式 harness、逐条重新审查历次全部论文定理，或复核裁决后整理的本页和验收摘要。惯性群延拓与诱导同构留作后续任务。
