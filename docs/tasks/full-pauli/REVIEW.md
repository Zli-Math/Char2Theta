# §3.1 式 (3.1) 独立审查报告

## 版本、范围与结论

审查日期：2026-11-07。审查者未参与写作，使用隔离上下文，未继续委派。依据原文、原始及最终文件、必要依赖和原始验收证据作出结论。

原始项目：`/private/tmp/char2theta-full-pauli-20261107/original`。初审候选：`/private/tmp/char2theta-full-pauli-20261107/candidate`。本报告最终对应交付项目：`/Users/zheli/科研/AI4MATH/Char2Theta`。Git HEAD 为 `288ff63f6711a7eff0ad44c3617587c31714f940`；交付包含工作区改动，故以下文件哈希才是本次审查的版本标识。

**总体结论：通过本次限定范围的独立审查。未发现需修正的数学错误、缺失假设、原文偏离、陈述弱化或未完成证明。实际中心核商、整个中心、阶数与原 Schrödinger 格作用的忠实下降均达到任务要求。最终机械验收证据已复核。**

范围包括 `Char2Theta/Section3/Heisenberg.lean` 新增模块说明及第 463–739 行，原有第 1–459 行作为上下文；`README.md` 第 171–173 行；`harness/tasks.json` 第 279–299 行；新任务清单及 `docs/tasks/full-pauli/` 文档。核对 PDF 第 6 页完整 §3.1，按需追溯 Section1/Section2 的导子、配对、格空间、Schrödinger 作用和相关 mathlib 定义。

| 文件 | SHA-256 |
|---|---|
| 原始 `Char2Theta/Section3/Heisenberg.lean` | `89b2c9d4da5eedf6e854578dddcd2afb3b352cb5bc9e6f8375c84a5fc629a483` |
| 交付 `Char2Theta/Section3/Heisenberg.lean` | `f1bbd5505b4518a4a00218f6177080fc8e6de225395650657e4b30558ec867f4` |
| 交付 `README.md` | `9c424b1982dc2b290b64f4150abfa6f1ed635e9cdff507b03819aebd75e85afa` |
| 交付 `harness/tasks.json` | `3f015205e9b8c060f035917a6dac10e94d01cc31f27c8437e0aff8035b0467ca` |
| 交付 `harness/tasks/full-pauli.json` | `b35a7e7148c636101cdea1a49e9334b81dd063ef291c06076cadacae2287af1c` |
| 交付 `docs/tasks/full-pauli/VERIFICATION.json` | `47414c1b9115f9ffd466f13d88a7bfee51f360917213a48052260eaceb8f882e` |
| 原文 `docs/Char2Theta.pdf` | `72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc` |

`PLAN.md`、`FORMALIZATION.md`、`STATUS.md` 的交付哈希也与 `VERIFICATION.json` 的记录及已审候选一致。既有数学声明和证明、工具链、依赖锁、验收器及 `Audit.lean` 没有因本轮修改。

## 实质审查

1. **实际商群与正合列（第 467–548 行）。** `heisenbergCentralKernel` 定义为原中心嵌入的像 `j(ker χ)`，正规性由原中心的交换性推出，`FullPauli` 确为实际群商。`fullPauliCenter` 通过原满射字符的泛性质构造；相容公式和单射性确保四个标量没有被进一步识别。标签满射与核等于中心像共同给出 `1→μ₄→P_full→R²ⁿ→1`。
2. **整个中心（第 558–629 行）。** 取商可能扩大中心，新增证明明确处理了这一点。交换子在原群中的中心坐标为 `2⟨v,w⟩`；落入中心特征核等价于相应字符值为 1。分别取两类单坐标测试向量，并使用 `characterModTwo_annihilator`，推出两部分模二标签均为零。第二部分的负号通过字符取逆正确处理。由此得到整个中心等于 `fullPauliCenter` 的像，再构造真正的群同构 `μ₄ ≃* Z(P_full)`。没有以首个商群的中心结论直接代替此步骤。
3. **阶数（第 631–649 行）。** 使用 mathlib 的核阶乘指数、核指数等于像阶数、复四次单位根计数，结合原 `card_R`，得到 `4q^(2en)`。有限性由首个商群的有限性传递至商群；独立消费者成功合成 `Finite (FullPauli ...)`。未将分歧情形的 `𝒪/(2)` 错换成剩余域，也未要求 `e=1`。
4. **原格作用及精确核（第 658–737 行）。** 中心算子等于恒等算子的反向推导使用原零标签 delta 函数在零点的值 1，避免空空间导致的虚假忠实性。任意作用核元素的交换子先落在原中心，再由标量检测及配对非退化性迫使其标签为零，最终识别精确核为 `j(ker χ)`。下降表示由原 `latticeHeisenbergRepresentation` 通过 `QuotientGroup.lift` 构造，忠实性由核相等推出。拉回定理和中心作用定理保留原函数空间、原字符及原算子。
5. **假设、边界与文档。** 群论结果保持有限 dyadic 扩张与原导子条件；表示使用既有兼容范数结构。没有加入非分歧、正秩、字符本身在 `A` 上忠实或表示忠实的假设。三个辅助结果删除未使用的有限维实例，属于加强陈述。独立核验覆盖 `n=0`，其中群阶为 4、下降表示仍忠实。README、任务索引和任务文档准确保留标准 `dn`-qubit Pauli 同构、式 (3.2) 及 Weil 正规化作用为后续工作。新增记号、标题层级、注释语言与现有文件一致；未发现影响理解的冗余。

Mathlib 复用符合任务要求：商群及满射同态泛性质、同态像同构、子群同构、群计数及单位根计数均复用现有库。新增的主要数学论证是原字符配对对标签的检测和原格作用核的识别，具有本项目特定内容。

## 独立验证与最终证据复核

审查端没有可用 Lean LSP 工具，已降级为源码阅读和从项目根执行 `lake env lean`。独立执行结果如下：

- `lake env lean Char2Theta/Section3/Heisenberg.lean`：退出码 0，无诊断。
- `lake build`：退出码 0，3,821 jobs；回放的 linter 警告来自本轮未改动的 Section1/Section2 文件。
- `lake env lean /private/tmp/char2theta-full-pauli-20261107/IndependentChecks.lean`：退出码 0。消费者核验实际商群的定义相等、有限性、完整正合列、整个中心同构、零秩阶数与忠实性、阶数的 `4·2^(2dn)` 等价表达，以及下降作用逐点还原原 Schrödinger 公式。
- 消费者对十四项任务定理和六项新增构造／实例打印传递公理依赖，均仅有 `propext`、`Classical.choice`、`Quot.sound`；新增源文件范围没有 `sorry`、`admit` 或自定义公理。
- 独立执行原 `Audit.lean`：退出码 0，审计 2,429 个项目声明，包括私有和生成声明，仅允许上述三项标准公理。

审查者的消费者和输出记录位于 `/private/tmp/char2theta-full-pauli-20261107/IndependentChecks.lean`、`independent-consumer.log`、`independent-audit.log`。消费者 SHA-256 为 `a614a660d920596c96228908f454a803d586bdaf4b5314e295678ff69a4b9d3f`。

正式交付的外部验收状态目录为 `/Users/zheli/科研/AI4MATH/review/char2theta_full_pauli_20261107/trusted-delivery`，最终运行目录为其中的 `runs/20261107-020109-109bb476`。审查者独立读取并交叉核验了 `result.json`、各原始日志、基线及实际交付文件：

- `result.json` 为 `VERIFIED`，所有四个命令阶段退出码均为 0，均无超时；其 SHA-256 `f6d18484599fa75360c153f4c6cf17a291e38426af4fea3e4c1fc62fe491b695` 与记录相符。
- 外层输出明确记录 `PASS contract`、17 模块静态覆盖、构建、14 项最终环境目标及公理审计全部通过。最终环境中的十四项声明按名称比较，其种类、模块及序列化类型与冻结目标完全一致；所有 17 个项目模块均在最终导入环境中。
- 实际文件与外部快照的全部 226 项文件契约哈希一致。外部 `checker.py`、`Inspect.lean`、`Audit.lean` 与本轮原始项目相应程序逐字节一致，并与快照记录哈希一致。
- 第一基线的完整证明契约验收结果为 `VERIFIED`，结果文件哈希与记录相符。第一、第二基线之间只改变记录中的三项辅助定理类型；第二基线与正式交付的全部目标类型相同。交付的十四个证明体与保存的 `proved-1.lean` 一致。
- `VERIFICATION.json` 所列交付文件哈希逐项匹配。保存的最后一次 LSP 诊断为完整、无错误或警告；退出清理的 `Event loop is closed` 已如实记录，不影响独立编译或最终验收结果。

固定工具链为 Lean `v4.32.0`，mathlib 固定提交为 `81a5d257c8e410db227a6665ed08f64fea08e997`。

## 按严重性列示的发现

- **阻断／高严重性确认问题：无。**
- **中低严重性确认问题：无。** 没有需要主 agent 修改后再次复核的事项。
- **未验证疑虑：未发现具有具体证据的待决数学疑虑。** 下列验证边界仍适用。
- **可选改善：无必须列出的建议。** 未因个人记号、排版或证明缩短偏好提出变更。

## 验证边界

本报告核验式 (3.1) 及与原格表示的联系，并检查所需前文依赖；没有重新进行前两章全部数学结果的独立语义审查。完整构建和公理审计覆盖当前项目，但复用了固定依赖缓存，没有从源码重建整个 mathlib。经典选择的使用符合项目标准，本次没有验证可执行的有限群枚举。

本轮仍未形式化标准 `dn`-qubit Pauli 同构、式 (3.2)、后续 Weil 正规化和第三章其余结果；本报告不为这些未交付内容背书。没有未解决的本轮确认问题。报告依据上述哈希版本；若数学源码、目标陈述或验收证据改变，需要相应复核。
