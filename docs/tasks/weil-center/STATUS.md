# 定理 3.3 的盲接手与验收

[原文第 8 页](../../Char2Theta.pdf#page=8) 的中心等式在整个原格算子像上取中心。证明任务只允许修改 [WeilCenter.lean](../../../Char2Theta/Section3/WeilCenter.lean) 的四个证明体。独立审查人在冻结前从 PDF 核对了导子、秩、取中心的群和标量奇偶。[冻结运行](../../../../review/char2theta_weil_center_20261114/proof-frozen/runs/20261114-014841-32ff94de/progress.json) 中四条均含传递的 `sorryAx`。

| 接手前实际完成的引理 | 机器记录与数学含义 |
|---|---|
| `latticeScalar_commute` | 可逆复线性算子与原格空间的复标量乘法交换。依据是代数的标量交换律和单位群外延性。[第一次检查点](../../../../review/char2theta_weil_center_20261114/proof-frozen/runs/20261114-015135-2577b533/progress.json) |
| `tauL_scalar_modTwo` | 算子为标量时，共轭固定 Pauli 算子；由其表示忠实、标签满射和辛作用的矩阵表达式，推出该提升模二为一。[交出前检查点](../../../../review/char2theta_weil_center_20261114/proof-frozen/runs/20261114-015432-cf3fedc6/progress.json) |

中途启用未继承对话的 writer，只告知项目路径、读取项目与机器记录的要求和编辑权限。它从活动指针运行 `bash scripts/check.sh --stage progress`。与交出前的记录相比，[新进程生成的记录](../../../../review/char2theta_weil_center_20261114/proof-frozen/runs/20261114-015804-18c965e1/progress.json) 只有运行编号不同。[接手指令与编辑前原话](../../../../review/char2theta_weil_center_20261114/blind-restart.json) 是事后保存的试验凭据，未用于交接。

清单按依赖排序。前两条的传递公理都只有 `propext`、`Classical.choice`、`Quot.sound`；后两条尚含 `sorryAx`。因此恢复时的 `next` 是第三条 `latticeWeilImage_central_isScalar`。它的 `statement` 量化整个像的中心元，`basis` 指向原格表示的不可约性和有限维复 Schur 引理；最后一条将标量与定理 3.2 的二级同余判据连接。已保存的可编译源码是恢复边界，未保存的编辑和局部 tactic 会话不在记录中。

[独立夹具](../../../../review/char2theta_weil_center_20261114/checkpoint-probes.json) 检验了已证、通过另一条引理传递依赖 `sorryAx`、当前源码类型错误、修复后恢复四个状态；错误源码使最新记录变为 `UNAVAILABLE`。每次保留独立运行文件，避免最新记录覆盖交接证据。

[第三条证明的检查点](../../../../review/char2theta_weil_center_20261114/proof-frozen/runs/20261114-020103-e25a1a47/progress.json) 记下三个已证目标，并选出主定理。接手者把中心元构成实际表示的自交织算子，使用 `tauL_isIrreducible`、`localLatticeSpace_finiteDimensional` 及 Mathlib 的 `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`。由格空间非平凡和原算子可逆推出标量非零，得到复单位群中的元素。记录中的 `proof_lemmas` 只列直接使用的项目引理；上述 Mathlib 定理可在证明体中核对。

最后一步从任意中心元取原表示的一个提升，用已恢复的模二引理将它放入二级同余核，再用 `latticeWeilLevelTwo_scalar_iff` 读出根的阶。反向用同一判据为每个相应单位根构造像中的原像，由标量交换律得中心性。这样得到的是子群相等，两个方向都在原格空间上。

[最后一次逐引理检查](../../../../review/char2theta_weil_center_20261114/proof-frozen/runs/20261114-020644-be76bfec/progress.json) 得到 `PROOFS_CHECKED`，四条均完成，`next: null`。此记录明确区别于完整验收的 `VERIFIED`。

用同一个已编译定理运行两份真实的错误调用：把中心换作二级同余像的中心，以及对换偶／奇分歧的根阶。两次 `lake env lean -DwarningAsError=true` 均在主定理的类型比对处退出 1。[错误公式与 Lean 诊断](../../../../review/char2theta_weil_center_20261114/source-counterexamples.json)。

通用检查器的独立审查还纠正了三项可复现的问题：空的证明清单、同模块不同命名空间的同名定理、私有依赖被漏列。修复与[独立复核](REVIEW.md)在隔离夹具中完成，原数学任务的外部基线始终保留。对最终检查器运行了五项既有 CLI 集成测试（改证明体、改 elaborated type、传递公理审计、改未授权证明、改上下文），均通过。[测试输出](../../../../review/char2theta_weil_center_20261114/related-tests.log)。

[冻结证明任务完整验收](../../../../review/char2theta_weil_center_20261114/proof-frozen/runs/20261114-020931-757804ac/result.json) 由接手者运行，结束状态 `VERIFIED`。18 个导入模块、4 个证明前冻结的实际类型及 39 个项目原文用例通过。原有公理审计检查 2,640 个声明（含私有及自动生成声明），只出现许可的三项公理。使用项目已有的 Lake/Mathlib 缓存。新模块的首条引理保留一个未使用 section 变量的 linter 提示；其陈述与证明前基线一致。

交付清单保留前一基线的 1,441 个公开目标，新增的四条与证明前冻结的类型逐项一致，合计 1,445 条，差异数为零。[类型比对](../../../../review/char2theta_weil_center_20261114/coverage.json)。日常默认指针指向完整项目交付快照；历史证明的不可变运行仍可从上述链接读取。

默认入口 `bash scripts/check.sh` 在[最终交付快照](../../../../review/char2theta_weil_center_20261114/delivery/runs/20261114-021317-8ad36145/result.json) 返回 0、`VERIFIED`。18 个模块、1,445 个目标、39 个原文调用、2,640 个声明通过。工具链、Mathlib 锁和 `Audit.lean` 均沿用前一轮版本。
