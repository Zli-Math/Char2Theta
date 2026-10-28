# Weil 平方指数二元关系与乘法性缺口：独立审查

审查日期：2026-10-22。审查者未参与撰写，使用隔离上下文；未读取此前审查报告，未递归委派，也未修改候选源码。

## 版本与范围

原始目录：`/private/tmp/char2theta-weil-multiplicativity-20261022/original`。
候选目录：`/private/tmp/char2theta-weil-multiplicativity-20261022/candidate`。
实际项目目录：`/Users/zheli/科研/AI4MATH/Char2Theta`。
本报告针对第二版候选、18:02 更新后的任务表及其实际安装版本，已完成安装一致性和最终验收复核。

| 文件 | SHA-256 |
|---|---|
| `Char2Theta/Section1/DyadicWeil.lean` | `b814e66a37b60355cb16af6583a3410ffb82441d64545d6eac21ae2472f9ff79` |
| `README.md` | `0f1e344cf9938e96dc935a7f055abdc00cabb148590868a14923aebb90690b02` |
| `harness/tasks.json` | `5ae4435265933bcc6dc095e13c6b7d861c317365df9bf738b93bf7bdb70d62a8` |
| `harness/tasks/weil-square-defect.json` | `f8606dbfb323368c37f62280adffaf81f90c6ecc3c2101192f48ad92f262def1` |
| `docs/tasks/weil-square-defect/PLAN.md` | `36c7688c91669298ee08780f7a03e42f8238636a137e6c354751b1dcf1b9b49f` |
| `docs/tasks/weil-square-defect/STATUS.md` | `0a6ab9f0bd40fc3d12f9220be158807bb9ad80b24a7ec76fb636cd43186f97de` |
| `docs/tasks/weil-square-defect/VERIFICATION.json` | `08498221a5c910bc1301be06a93521067758412f99f22232685298c2a4a3842c` |

审查了上述文件的增量、`REVIEW_TARGET.sha256.json` 和 `VERIFICATION.json`，并结合 `DyadicWeil.lean` 中二次型数据、Gaussian 积分、归一化指数、换元、对角乘法性及实际交织群的上下文。重点为新增的三个定义和十二个定理（第 4038–4256 行）。按 `AGENTS.md`、项目 `char2theta-proof` 技能和 harness 规则检查交付边界。

参考核对包括 `docs/Char2Theta.pdf` §1.3–2 的导子与 Fourier 约定，Chinello–Turchetti §4.3 的式 (22)、(23) 及 §5 的平方特征构造，以及 dyadic Addendum。式 (22)、(23) 所在第 23 页和 Addendum 第 1 页另经渲染核对。文献结论未作为 Lean 假设或公理。

## 总体结论

**本次交付的二元关系、乘法缺陷恒等式及 Pfister 等价归约正确，未发现新增声明、证明或说明中的确认错误。候选版本已通过完整机械验收与独立类型／公理检查；实际安装文件与候选一致，且在实际项目根目录通过了新的完整冻结验收。用户要求的总目标仍未完成，不能据本报告宣称已经证明一般乘法性、构造平方特征或得到导出核 `c²=1`。**

`harness/tasks.json` 第 83–85 行的 `proved` 仅覆盖其明确列出的局部任务；第 92–96 行的 `metaplectic-cover` 仍为 `in_progress`。README 第 113 行、STATUS 第 3–6 行和验证记录均如实说明三个总目标未完成，因而此次任务表状态更新没有夸大数学覆盖。

## 按严重性记录的发现

### P1：确认的完成度缺口——用户优先要求的一般乘法性尚未证明

- **位置：** `DyadicWeil.lean` 第 4234–4253 行，`rankOneWeilSquare_mul_iff_pfister_sq`；`STATUS.md` 第 32–50 行。
- **证据：** 最终定理的结论为 `h(ab)=h(a)h(b) ↔ γ(⟨1,-a,-b,ab⟩)²=1`。其右侧没有后续无条件证明；新增目标清单也没有一般乘法性、实际 `LocalIntertwiner` 上的平方特征或导出核标量的二阶约束。对原始／候选源码的比较显示既有交织群及核定理没有改变。
- **影响：** 这是正确的归约，但还没有满足用户要求的第一个数学里程碑，后续两个目标亦未推进到所需定理。此项是任务完整性缺口，不是已提交定理的数学反例或 Lean 证明错误。
- **建议：** 保持现有未完成标记；继续在相同域、导子和归一化下证明所有非零 `a,b` 的 Pfister 指数平方为一，或直接证明一般 `h` 乘法性。随后还须在实际交织群上验证乘法相容性并构造标量限制为 `c ↦ c²` 的同态，才能利用交换目标消去导出群。不能以本次等价归约或机械 `VERIFIED` 替代这些结论。

没有发现其他确认错误，也没有需要作为缺陷报告的可选风格改动。新增注释说明各式的数学含义，记号与现有文件一致；局部的非零性推导重复服务于独立证明，没有发现影响阅读的实质冗余。

## 数学实质核对

1. **对象与条件。** `rankOneWeilSquare` 按定义就是原有 `normalizedRankOneWeilIndex` 的平方，后者为 `γ(ax²)/γ(x²)`。独立例子以 `rfl` 核对该展开。域条件仍为有限维 `ℚ_[2]` 赋范代数中的域，`hψ` 仍为 `HasConductorFour (Integers F).toSubring ψ`。没有增加平方根、Hilbert 符号、特定剩余域或偶数扩张次数假设。Haar 测度和 Fourier 核仍来自原有定义。
2. **二次型数据外延性。** 第 4050–4063 行利用相同二次型的两个极化恒等式相减、消去非零的 `2`，再用坐标点积非退化性识别极化映射。特征零由已有 `NormedAlgebra ℚ_[2] F` 提供，没有忽略 dyadic 域中 `2` 虽非单位整数但作为域元素仍非零这一差别。
3. **二元换元。** 第 4067–4101 行的变换矩阵为 `[[1,b],[1,-a]]`，行列式为 `-(a+b)`；给出的逆变换在 `a+b ≠ 0` 下正确。直接展开得到 `a(x+by)²+b(x-ay)²=(a+b)x²+ab(a+b)y²`，所以拉回方向和第二系数均正确。第 4171–4182 行使用原有换元不变性和对角乘法性得到相应指数恒等式；取 `s=1` 后确实得到所写 Steinberg 关系。
4. **缺陷公式。** 令 `G(a)=γ(ax²)`、`z=G(1)`，则 `κ(a,b)=G(a)G(b)/(zG(ab))`。所有分母的非零性均由既有模长一结论保证。cocycle 式是此乘法缺陷的代数恒等式；`κ(a,-a)=1` 正确使用了负号共轭与平方类不变性，并覆盖二元换元不适用的和为零情形。它们没有被误当成一般双乘法性或二阶性。
5. **Pfister 归约。** 原有对角乘法性和 `G(-a)=G(a)⁻¹` 给出 `γ(P)=zG(-a)G(-b)G(ab)=κ(a,b)⁻¹`。这正是第 4212–4231 行的乘积等于一结论，非倒数方向错误。再结合 `h(a)h(b)=h(ab)κ(a,b)²` 及 `h(ab) ≠ 0`，得到最后的逐对等价。新增证明没有以目标本身作为前提。
6. **dyadic 文献边界。** Addendum 保留 `γ(P(a,b))=(a,b)` 和判别式平方公式，撤回一般 dyadic 情形下所有未归一化指数均为四次单位根的断言。候选归约及 STATUS 的提醒与此一致。这里仅核对文献所支持的路线；文献中的四元数范数计算或 Hilbert 符号结论仍没有被本次代码形式化。

## 验证证据

- **完整冻结验收：** 直接读取外部 `trusted-v2/checker.py` 的检查流程及本版实际运行目录 `trusted-v2/runs/20261022-180032-0fa2a1d7/`。`result.json` 为 `VERIFIED`；导入覆盖、构建、最终环境检查和公理审计均退出 0，未超时。该 checker 只在 `all` 模式完成陈述／定义契约检查及全部阶段后发出此状态。构建日志为 `Build completed successfully (3717 jobs)`。
- **完整公理审计：** 同目录 `03-audit.log` 实际报告检查 1,649 个项目声明（含私有及生成声明），仅允许 `propext`、`Classical.choice`、`Quot.sound`。
- **独立检查：** 审查者在候选根目录、指定工具链路径下运行 `lake env lean /private/tmp/char2theta-weil-multiplicativity-20261022/reviewer/TypesAndAxioms.lean`，退出 0。检查了关键声明的完整类型、用户指定 `h` 的定义展开、一般系数的等价定理及 Steinberg 定理，并对全部 15 个新增声明逐一执行 `#print axioms`；仅出现上述三个标准公理。输出位于 `reviewer/types-axioms.log`。可用工具集中没有 Lean LSP，本项采用项目允许的命令行降级，没有把作者的局部 LSP 声明当作独立验证结果。
- **源码／配置保持：** 原始与候选的数学源码只有 `DyadicWeil.lean` 改变，原有声明未变；新增源码无 `sorry`、自定义公理或 `native_decide`。独立字节比较确认工具链、依赖锁、原有 Audit、验收程序、项目指令和原论文 PDF 等 17 个既有受保护文件未变，记录见 `reviewer/independent-file-check.json`。
- **版本标识：** 上表哈希独立计算，与 `REVIEW_TARGET.sha256.json` 相符。任务表的最终 `proved` 更新已另行复核；其范围仍明确排除三个未完成总目标。

## 实际安装版本复核

复核对象为实际项目和证据目录 `/Users/zheli/科研/AI4MATH/review/char2theta_weil_square_defect_20261022`，没有修改实际源码或复用其他任务的验收结论。

- **文件一致性：** 独立逐字节比较确认源码、README、任务表、任务 JSON、PLAN、STATUS 与已审候选相同，关键受保护配置也相同。最终验证记录更新后，重新核对 `REVIEW_TARGET.sha256.json` 所列全部七个哈希，并确认实际版本和候选同步版本完全一致。详见审查者的 `reviewer/installed-file-check.json`。
- **新根目录基线：** 独立解析 `trusted-v2/baseline.json` 和实际证据目录的 `trusted-final/baseline.json`，两者仅 `root` 字段不同；任务、8 个源模块、15 个目标、216 项契约及三个可信检查文件的哈希全部一致。另直接比较 `checker.py`、`Inspect.lean`、`Audit.lean`，字节相同；实际 `.harness/active.json` 指向该 `trusted-final`。详见 `reviewer/installed-baseline-check.json`。交付的 `baseline-comparison.json` 与独立结果一致。
- **实际完整验收：** 直接核对 `trusted-final/runs/20261022-180954-44a51eca/result.json`，其根目录为实际项目，状态为 `VERIFIED`，各执行阶段均退出 0 且未超时。`01-build.log` 报告构建成功（3717 jobs），`03-audit.log` 报告检查 1,649 个项目声明且仅依赖三个允许的标准公理。这是实际安装后执行的完整检查，不是候选运行的改名记录。
- **最终记录：** `VERIFICATION.json` 的 `final_status` 已更新为 `VERIFIED`，`final_run`、活动基线、目标数量、公理审计数量及基线比较信息均与直接证据相符；`user_goal_status` 仍明确为未完成。归档的候选运行结果及独立类型／公理日志与审查时的原件逐字节相同。作者的历史 LSP 和全量原始文件保留声明没有被当作本次独立检查的替代证据。

安装复核没有发现新增问题，数学审查结论不变；P1 完成度缺口仍未解决。

## 未验证事项及限制

本报告没有证明待缺的局部算术结论，没有复核全篇论文或重新从零构建 Mathlib；也没有独立重演作者历史 LSP 会话、搜索过程或第一版基线创建过程。原有分析证明按与新增结论相关的定义和推理接口审查，并由本版全项目审计覆盖其传递公理依赖。完整 checker 与缓存 Mathlib 的运行不构成对恶意元程序或同账号篡改的安全隔离。

候选审查与实际安装复核均已完成。若源码或已列文档继续改变，须按新哈希复核；本次机械通过和安装一致性不消除上述 P1 数学完成度缺口。
