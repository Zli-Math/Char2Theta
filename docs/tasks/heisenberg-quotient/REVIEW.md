# §3.1 首个 Heisenberg 商群独立审查

审查日期：2026-11-07。审查者为未参与起草、以隔离上下文启动的独立 reviewer；未读取主对话，未递归委派，未修改项目源码或配置。

## 版本与范围

原始版本为 `/private/tmp/char2theta-heisenberg-20261107/original`；先审查同目录下的 `candidate`，再复核实际交付目录 `/Users/zheli/科研/AI4MATH/Char2Theta`。最终源码 `Char2Theta/Section3/Heisenberg.lean` 共 459 行，SHA-256 为 `89b2c9d4da5eedf6e854578dddcd2afb3b352cb5bc9e6f8375c84a5fc629a483`。

审查包括新增源码全部声明、总入口、README 的全部本轮改动、任务清单与任务 JSON，以及 `docs/tasks/heisenberg-quotient/{PLAN,FORMALIZATION,STATUS}.md` 和最终 `VERIFICATION.json`。将新增内容置于原有配对、导子、Schwartz–Bruhat 空间、格子空间和局部 Schrödinger 表示的上下文中核对。原文参考 `docs/Char2Theta.pdf` 第 3 页 §1.3、第 4 页群律与式 (2.1)、第 6 页 §3.1，并核对了相关页面图像。

本轮数学目标是 `H_L=L×𝒪`、`N_L=2L×4𝒪`、实际商 `H_L/N_L` 的中心 `A`、中心特征 `χ:A→μ₄` 的满射与 `d>1` 时非忠实性，以及原 Schrödinger 作用在 `S_L` 上的限制和下降。进一步商 `P_full`、其精确中心和阶数、Pauli 同构、式 (3.2) 及后续正规化作用不在本次完成范围。

## 总体结论与发现

**本轮指定范围通过独立审查，未发现需要修正的确认问题。** 新增形式化忠实于原文对象、乘法和字符约定；公开接口确实作用于原 `LocalLatticeSpace`，而非替换的抽象空间。最终文档如实区分本轮完成范围和后续任务。独立消费端编译、独立全项目公理审计及最终外部 harness 证据均通过。

按严重性分类：

| 类别 | 结果 |
|---|---|
| 严重／高优先级确认错误 | 无 |
| 当前仍存的一般确认错误或遗漏 | 无；一项已修正的验证记录见末尾复核说明 |
| 尚未确认的具体疑虑 | 无；验证边界另列于下文 |
| 可选改进 | 无需为本轮交付另行修改 |

目前没有待修复或待复核的条目。以下列出支撑结论的具体核对点，不将它们冒充错误发现。

## 实质审查依据

| 位置 | 核对内容与结论 |
|---|---|
| `Heisenberg.lean:23–75` | `N_L` 直接由 `(2u,4a)` 定义，闭合和共轭公式使用原交替配对。共轭中心坐标是 `4(a+⟨g.label,u⟩)`；没有引入 `1/2` 或把零中心坐标的深标签集合错误地当作子群。商为 mathlib 的实际正规子群商。 |
| `Heisenberg.lean:198–234` | 整数坐标模型到原局部群的映射保持乘法、单射，且像恰为标签和中心坐标均整的元素，足以将模型识别为原 `H_L`。 |
| `Heisenberg.lean:78–191` | 标签投影满射，中央 `A` 嵌入单射，标签核恰为该嵌入的像。证明使用实际群商，不假设商乘法能直接按每个坐标下降。 |
| `Heisenberg.lean:237–291` | 中心的反向包含由交换子 `2⟨v,w⟩`、`2a∈4𝒪 ↔ a∈2𝒪` 和标准坐标测试得到；故证明的是整个中心，而不只是中央子群。有限性由有限核及有限标签群得到。没有增加非分歧假设。 |
| `Heisenberg.lean:296–347` | `χ` 是原 `conductorCharacter` 的值域限制。导子非退化性及 `2≠0` 给出平方非平凡的四次单位根，再用 mathlib 的原始单位根结果证明满射。`d>1` 的非单射性复用原 `A` 的字符障碍；没有将导子条件改为普通字符核等于 `4𝒪`。 |
| `Heisenberg.lean:356–455` | 完整 `N_L` 在原 Schwartz–Bruhat 空间中的固定向量恰为原 `S_L`；正规性给出稳定性，商的通用性质给出下降表示。消费端直接推出原式 (2.1) 的逐点公式和中央坐标按 `ψ(t)` 作用，排除了仅有抽象表示而未与原作用连接的可能。 |
| 总入口、README 和任务文档 | 新模块从总入口可达，旧依赖链保留。README、STATUS 和 backlog 一致将式 (3.1) 的进一步结论及式 (3.2) 留给后续任务。README 对积分规范根生成的旧句仅按既有 `integralCanonicalRoots_generate` 更正，有现存定理依据。中文导读、英文声明注释及记号延续项目风格，未发现明显冗余或影响理解的跳步。 |

另核对形式化阶段的假设调整：四个纯代数目标去掉 `FiniteDimensional`，结论更强；其余十七个目标陈述不变，其中十五个序列化类型逐字相同，两个仅匿名实例绑定变量名称变化。对这两项擦除绑定变量名后，序列化结构相同。`proved-1.lean` 与最终源码的差异也确认二十一项定理证明体未改变；其余差异是变量作用域调整及换行。最终任务类型与 `baseline-2` 全部一致，这项调整已作为新的形式化基线明确记录。

## 验证结果

审查者执行并检查了：

1. 候选目录直接运行 `lake env lean Char2Theta/Section3/Heisenberg.lean`，退出码 0，日志无诊断。
2. 独立编写 `/private/tmp/char2theta-heisenberg-20261107/reviewer-consumer.lean`，只从 `import Char2Theta` 消费公开接口；在候选和实际安装目录分别编译，均退出码 0。覆盖无有限维假设的代数接口、中心刻画、有限性、字符性质、原空间固定性、稳定性、逐点 Schrödinger 公式及中心作用。
3. 在实际安装目录独立运行原 `Audit.lean`，退出码 0；2399 个项目声明只依赖 `propext`、`Classical.choice`、`Quot.sound`。消费端对五个关键结论另行 `#print axioms`，结果一致。新增源码未出现 `sorry`、自定义公理或绕过内核的构造。
4. 实际安装的八项交付文件均匹配 `installed-files.json`。与原始快照比较，原有十五个数学源码、`Audit.lean`、工具链、依赖锁、harness 检查程序和原文 PDF 未改变。
5. 查阅最终可信外部检查原始结果及各阶段日志：状态 `VERIFIED`；源码／陈述契约、导入覆盖、`lake build`、二十一目标的环境与类型覆盖、原审计全部通过，无超时。构建完成 3821 个任务。冻结的 `checker.py` 与原始 `scripts/harness.py` 哈希相同。

最终外部状态目录为 `/Users/zheli/科研/AI4MATH/review/char2theta_heisenberg_20261107/trusted-delivery`，完整结果为其 `runs/20261107-013315-efae0bcf/result.json`，SHA-256：`77bf4a78b9cb178bc3380a4904b82780d28954ae9db6090564ca8a3b2c1bb73d`。

最终 `docs/tasks/heisenberg-quotient/VERIFICATION.json` 的 SHA-256 为 `e8efff1b7fd38c9789824fc57c6899ade484f94f1adcffc69850e5a8f7db71ae`。已自行检查其结果文件哈希、阶段退出码、交付源码哈希及目标类型对应关系，未仅依赖摘要中的成功声明。原始证明基线的完整检查结果也为 `VERIFIED`。

独立执行日志保存在本轮临时证据目录中的 `reviewer-source.log`、`reviewer-consumer.log`、`reviewer-delivery-consumer.log` 和 `reviewer-delivery-audit.log`。使用固定 Lean `v4.32.0` 和 mathlib 提交 `81a5d257c8e410db227a6665ed08f64fea08e997`。

## 验证记录末尾修正复核

低优先级记录错误，已修正：`VERIFICATION.json` 的 `lean_lsp.shutdown_cleanup_warning` 原先沿用了旧轮次的 `Event loop is closed` 描述，最终改为 `null`。本轮外部归档 `lsp-stderr.log` 实为零字节，最终 `lean_diagnostic_messages` 记录为完成、成功、未超时，且 `items` 与 `failed_dependencies` 均为空。原描述会错误暗示本轮出现过清理警告，不影响数学源码或已通过的 harness 结果；当前修正符合日志，无需进一步修改。

复核时将最终 JSON 的该字段临时还原为原描述并按原格式序列化，得到此前记录的完整 JSON 哈希，确认只有这一字段发生变化。再次核对八项安装文件的哈希全部匹配，原始完整检查仍为 `VERIFIED`，结果哈希仍为 `77bf4a78b9cb178bc3380a4904b82780d28954ae9db6090564ca8a3b2c1bb73d`。本次只核对相关文档与日志，未重跑无关数学测试。

## 验证边界

- 本报告不认证尚未形式化的 `P_full`、其精确中心／阶数、Pauli 同构、式 (3.2) 或后续协变结论，也不据本轮通过宣称全文完成。
- 审查复用固定的 mathlib 依赖缓存，没有从零重建其全部依赖，也没有重新独立推导所有既有项目定理；对相关旧定义与直接使用的关键接口做了上下文核对。
- 商代表元使用经典选择，有限性是数学命题；未验证可执行有限群枚举，文档也未承诺此功能。
- 本 reviewer 未直接获得 Lean LSP 工具，故使用源码阅读与明确工作目录的 `lake env lean` 检查。全项目完整 harness 由主执行器运行，reviewer 查阅并核对其原始记录，同时独立重跑消费端与公理审计。
- 完整检查针对既定可信程序与现有环境；它不构成对同账号篡改可信快照或恶意编译器的安全隔离证明。

没有本轮范围内尚待解决的审查问题。报告对应上述最终交付哈希；本 reviewer 未提交或推送任何内容。
