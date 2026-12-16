# 定理 3.2 群阶独立审查

独立审阅代理在冻结前核对了原文和陈述，在证明完成后复核了四个证明体、公开调用、任务恢复和验收程序。审阅者未参与证明写作。本轮数学审查结论为通过，范围是原格表示下二级同余像的阶。原文按 2026-10-09 版，工具链为 Lean 4.32.0，Mathlib 修订为 `81a5d257c8e410db227a6665ed08f64fea08e997`。

## 原文、陈述和证明

对照[原文第 7 页](../../Char2Theta.pdf#page=7)，引理 3.1 给出标签理想 $J=\varpi^{\lfloor e/2\rfloor}R$。定理 3.2 给出 $\tau_L(\widetilde K(2))=P_J$ 及 $|P_J|=m_e q^{2n\lceil e/2\rceil}$，其中 $m_e$ 在奇分歧时取 4，在偶分歧时取 2。冻结前逐项核对了有理整数 2 生成的同余理想、原格作用、实际剩余域基数，以及从原导子条件和正秩调用的[公开用例](../../../harness/SourceContracts.lean)。用例使用有限扩张的谱范数和 Borel 结构，没有额外的非分歧条件。

| 证明 | 复核内容 |
|---|---|
| `residueIdealLayer_card` | 对 $s\le e$，由 $(2)=\mathfrak m^e\subseteq\mathfrak m^s$ 将二重商化为 $\mathcal O/\mathfrak m^s$，其基数为 $q^s$。由加法商群的基数关系和 $q^s>0$ 消去因子，得到理想层的基数 $q^{e-s}$，包含 $s=0,e$。 |
| `latticePauli_normalForm_injective` | 将原格算子 $zX_bZ_a$ 转到有限函数上，直接计算它在 $y$ 处的值。对零点的示性函数在 $b$ 处求值识别平移标签；常函数在 $b$ 处识别标量，在 $x+b$ 处识别调制字符，再由原二元配对的非退化性得到调制标签。 |
| `pauliJ_card` | 用已有成员判据的两个方向，在实际子群与 $\mu_{m_e}\times J^n\times J^n$ 之间建立集合双射。参数顺序与 $X_bZ_a$ 一致。复数单位根数为 $m_e$，两组标签各贡献 $|J|^n$，并由 $e-\lfloor e/2\rfloor=\lceil e/2\rceil$ 得到指数。 |
| `metaplecticLevelTwo_tauL_image_card` | 从原提升子群经 `tauL` 的像出发，由已证像等式转到同一个 `pauliJ`，直接应用上项。正秩假设只在接回实际像时使用。 |

四个声明完整见[最终 Lean 源码](../../../Char2Theta/Section3/CongruenceOrder.lean)。项目的[覆盖表](../global-review/COVERAGE.md)已将本次群阶与定理 3.3 的整个 Weil 像中心分别列出。

## 独立验证

| 观察对象 | 实际结果 |
|---|---|
| 冻结和证明期验收 | [外部冻结基线](../../../../review/char2theta_order_pilot_20261113/proof/baseline.json)仅开放这四个证明体。其 SHA-256 为 `9aa6eb583f1503a830c2388dc0acc3298eb9e8a4bb371a230cb4b727d1675018`。[完整记录](../../../../review/char2theta_order_pilot_20261113/proof/runs/20261114-000346-aec37abe/result.json)为 `VERIFIED`，各命令均以 0 退出且无超时。17 个项目模块进入总入口，最终环境中的四项类型与冻结记录逐项相同，38 个原文用例通过，原 `Audit.lean` 检查了 2,636 个项目声明。 |
| 群阶公式的判别力 | 独立提取公开用例，分别用 `lake env lean -DwarningAsError=true` 检查原公式、把阶数指数改为 $2n\lfloor e/2\rfloor$、把标量因子改为恒 4。退出码依次为 0、1、1。两个错误版本均在调用最终定理处报告 `Type mismatch`，诊断的差异位于相应指数或系数。对该定理执行 `#print axioms` 只列出 `propext`、`Classical.choice` 和 `Quot.sound`。 |
| 单项检查读取的构建产物 | 独立运行现有的 `test_changed_elaborated_type_checked_after_edit` 和 `test_custom_axiom_rejected_by_original_audit`。两项均通过。真实 Lean 小项目在缓存产生后修改源码、直接执行各自的单项检查，改类型和加入额外公理都遭到拒绝。另核对了[构建后检查的阶段记录](../../../../review/char2theta_order_pilot_20261113/freshness-probes.json)，其中 `audit` 检出 `sorryAx`，`environment` 检出目标类型变化。 |
| 中途恢复 | 已核对[保存的中间文件](../../../../review/char2theta_order_pilot_20261113/OrderMidProof.lean)。其第一个证明及前文与最终源码逐字节相同，其余三项及上下文与冻结骨架逐字节相同。[交接记录](../../../../review/char2theta_order_pilot_20261113/midproof-handoff.json)与[新 LSP 进程的恢复记录](../../../../review/char2theta_order_pilot_20261113/midproof-resumed.json)一致。恢复结果列出三个待证声明的诊断，下一目标是有序算子的单射性。此项是用中间源码重放的受控进程重启，任务完成进度保存在文件中。 |

已确认并复核修正的问题是单项 `environment` 和 `audit` 原先可能读取旧编译产物。修改后两项检查都会先执行 `lake build`。本次未发现需要修改的数学陈述或证明。此次独立验证复用了固定依赖缓存，对完整验收核读外部运行记录，对公式变体和上述两项现有集成测试另行执行。

## 最终交付

独立核对了两个阶段的外部记录。[第一次初始化](../../../../review/char2theta_order_pilot_20261113/delivery/runs/20261114-000812-8f481390/result.json)在构建的 600 秒限时处得到 `BASELINE_INCOMPLETE`。当时该目录没有生成 `baseline.json`，活动指针仍指向前一次任务。随后的[交付基线](../../../../review/char2theta_order_pilot_20261113/delivery-final/baseline.json)冻结全部源码和 1,441 项目标，没有可编辑证明体；与证明快照相比，可信 checker、检查器、审计程序及原文用例的哈希一致。逐项比较，原有 1,437 个公开声明的模块和精化类型全部保留，新增四项与本次证明前冻结的类型完全一致。

活动指针现指向 `delivery-final`。[默认入口的最终完整验收](../../../../review/char2theta_order_pilot_20261113/delivery-final/runs/20261114-002926-36ea610f/result.json)为 `VERIFIED`。此次记录的所有外部命令均以 0 退出且无超时。最终环境记录与全部 1,441 个冻结目标逐项相同，38 个原文用例无诊断输出，原公理审计通过全部 2,636 个声明。本次证明及其在总入口发布的群阶结论通过独立审查。
