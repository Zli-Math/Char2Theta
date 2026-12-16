# 第二章规范根提升独立审查报告

审查日期：2026-11-04。审查者：独立 reviewer agent；未参与起草，未继承作者对话，未修改 Lean 源码，未继续委派。

## 版本、范围与结论

审查对象为 `Char2Theta/Section2/CanonicalRoots.lean` 全文（交付版 596 行）、总入口、README、任务索引、`canonical-roots.json`、本任务 PLAN、STATUS 和 VERIFICATION；同时检查有关第一章定义、定理及原始验收证据。原始对照为 `/Users/zheli/科研/AI4MATH/review/char2theta_roots_20261104/original`。交付项目为 `/Users/zheli/科研/AI4MATH/Char2Theta`；临时 `candidate` 中上述交付文件已逐字核对为相同版本。

新模块交付版 SHA-256：`daabe7678db3ffff643d3a542c2b3998ff71b80491d93ce587cc449a0d0e03ca`。首轮实质审查及独立编译的版本为 `65c7b09f9785fa747fd13915a327f1a94df3f7493ba790a9b4683dca87159500`；只逆转两处断行即可精确恢复该哈希，故交付版没有改变定义、陈述或证明步骤。下文源码行号均指交付版。

**实质审查结论：未发现须修复的数学、逻辑或覆盖声明错误。** 当前成果完成所列 37 个目标，并将式 (2.2) 的三类加法提升及其算子公式接到原实际群与表示。它不是第二章全章完成证明。仅有不影响正确性的样式及通用性建议。v4 与实际交付目录的完整机械验收均已通过。独立实质审查及最终交付复核完成；未解决事项只有下列非阻塞建议及明确保留的后续数学范围。

## 依据与审查方式

- 读取原 PDF 第 3–4 页，独立提取文本并渲染第 4 页核对式 (2.1)、式 (2.2) 和 §2.1 上下文。PDF SHA-256 为 `72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc`。
- 查阅 [Takeda–Wood §1.3](https://arxiv.org/html/1506.05445#S1.SS3) 的规范根提升、Weyl 根词、Fourier 核及三类根作用约定；只据其直接相关公式作参数核对。
- 追溯 `DyadicLatticeModel`、`DyadicWeil`、`DyadicMetaplectic`、`DyadicTopology` 中实际群、投影、核、Haar 因子、辛坐标、Schwartz–Bruhat 表示和格表示的定义及有关证明。
- 比较原始与交付文件，并读取冻结任务、机器生成的 import/目标环境记录、构建和公理日志；作者 STATUS 不作为证明证据。
- 本审查会话没有直接暴露 Lean LSP 工具，故按项目规则降级为独立 `lake env lean` 文件编译，并另核对提供的 LSP 原始请求和最终成功诊断。没有改动工具链、依赖锁或审计文件。

## 实质核查

| 范围与位置 | 核查结果 |
| --- | --- |
| `CanonicalRoots.lean:90–124`；`DyadicTopology.lean:868–884` | `Mp` 是既有 `localIntertwinerDerived` 的别名，投影未替换。核平方定理从原实际核的标量性及既有平方特征推得。唯一性证明令 `u=t/2`，把两提升在 `u` 处的差放入中心二阶核，再平方得到在 `t` 处相等。中心性与二阶性质均由已证定理提供，无额外连续性、满射性或提升存在性假设；也没有仅由协变性擅自选择中心符号。 |
| `CanonicalRoots.lean:24–86, 135–178` | 坐标剪切沿用原 `rootShear`，未重定义函数约定。坐标伸缩的共轭将参数 `t` 变为 `2t`，因此实际归一化换元算子的交换子恰给出参数 `t` 的剪切，确实属于原导出群。Haar 因子证明使用其正性、乘法性及共轭不变性，得到正数 `s=s²`，故 `s=1`；参数允许在整个 `F` 中，不依赖整性或未经证明的行列式归一化。 |
| `CanonicalRoots.lean:181–267, 399–453` | 长根使用 `t·yᵢ²`，和根使用 `2t·yᵢyⱼ`；`i≠j` 显式保留。相应固定基矩阵分别为 `[[I,tEᵢᵢ],[0,I]]` 和 `[[I,t(Eᵢⱼ+Eⱼᵢ)],[0,I]]`。差根为 `diag(I+tEᵢⱼ,I−tEⱼᵢ)`，与函数换元 `y↦y+t yᵢeⱼ` 的转置/逆约定一致。交换指标亦包含负差根。三条点态公式与原文式 (2.2) 一致。 |
| `CanonicalRoots.lean:271–315, 473–562` | L² 接口为原 `derivedIntertwinerOperator` 的实际算子等式。整数参数的固定基矩阵给出原 `metaplecticK` 成员资格；`integralCanonical*Root` 只是其子类型封装。`tauL_canonical*Root` 经既有包含映射与 `omegaPsi` 的限制相等，直接接到原 `latticeShear`、`latticeShortRoot`、`latticeLongRoot`，没有用另一个有限表示替代实际 `τ_L`。 |
| `CanonicalRoots.lean:318–370, 456–470, 565–593` | 负二次根使用 `𝓕⁻¹ M_{−tQ} 𝓕`。原正号 Fourier 对应 `[[0,I],[−I,0]]`，故该负参数恰产生正的左下块 `tS`。与实际 `derivedIntertwinerWeyl` 的共轭相等由中心标量抵消推出；Weyl 本身仍保留原 Gaussian 积分定义的 `localWeilIndex(∑xᵢ²)`，没有错误删除标量。一般对称矩阵版本包含负长根与负和根的专门情形。 |
| 全文及任务文档 | 继承原有限 `ℚ₂` 扩张、导子条件、测度实例与记号；没有增加用来代替本轮结论的数学假设。主要构造复用 `LinearEquiv.piCongrRight`、`QuadraticMap.proj`、`Commute.mul_pow`、交换子定理、`Matrix.transvection` 与既有分析定理。源码的中文模块导读、英文声明说明和命名形式与相邻模块相容；未发现应合并却影响阅读的实质冗余。 |

## 发现与建议（按严重性）

### 确认问题

未发现阻塞性或需要修复的正确性、完整性、逻辑严谨性及原文识别问题。没有把有限层稳定性误写为不可约性，也没有把本轮目标误列为整个第二章已完成。

### 可选改善（低严重性，非验收阻塞）

1. **局部样式警告。** 位置：新模块第 30、34 行。证据：独立编译及 v4 构建均报告 `unnecessarySeqFocus`。影响：只增加少量战术语法冗余，不影响证明或公理依赖。建议：在以后获准的证明维护中将相应 `<;>` 组合简化；无需为当前交付修改已冻结定义。
2. **基础剪切引理携带可省略的实例。** 位置：第 40、45、52、375、393 行。证据：编译器报告 `unusedSectionVars`；前几个引理不需 `[NormedAlgebra ℚ_[2] F]`、`[FiniteDimensional ℚ_[2] F]`，后两个还不需测度与 Borel 实例。影响：只缩窄这些辅助 API 的通用性，实例在原文局部域语境均已成立，并非额外的待证假设。建议：若后续确需跨更一般域复用，再在新的形式化阶段用 `omit` 整理并重新冻结；当前证明阶段不应为消除警告改陈述。

初审看到的两处超过 100 列的长行已经在交付版断行；复核确认改动仅为排版，不再列作未解决建议。

### 未验证疑虑与验证限度

没有具体证据支持尚未确认的数学缺陷。以下属于审查边界：

- 本轮不证明参数模 `4𝒪`/`2𝒪` 下降、负根积分 `τ_L` 专门接口、积分根生成 `K̃`、命题 2.1 不可约性、深同余分裂或后续商群识别。README、STATUS 和新增 backlog 已明确保留这些范围。
- 规范性在当前固定基矩阵及加法同态提升的意义下核对；没有另建抽象根数据/全部 Chevalley 关系，也没有证明一般 Weyl/torus 关系或一般未归一化 Weil 指数阶数。
- 手工检查以本轮新增内容及必要第一章依赖为范围，未从头重审全部第一章或论文。机械审计覆盖全部已导入项目声明，但依赖原工具链和现有 Mathlib 缓存；没有从零重建 Mathlib，也不构成对恶意元程序或同账号篡改可信目录的隔离保证。

## 机械验证与交付复核

1. 独立执行 `lake env lean Char2Theta/Section2/CanonicalRoots.lean`：退出码 0；原始日志为 `/Users/zheli/科研/AI4MATH/review/char2theta_roots_20261104/reviewer-compile.log`。仅上述 7 条警告，无错误。该次编译针对 v4 内容；交付版两处断行已逐字反演核对。
2. 持久证据目录 `/Users/zheli/科研/AI4MATH/review/char2theta_roots_20261104` 中的 v4 完整运行 `baseline-v4/runs/20261104-214112-67b532f0/result.json` 为 `VERIFIED`，五个命令阶段均退出 0，无超时。读取原始日志确认 `lake build` 成功（3733 jobs）、最终环境包含新模块。按全名独立比对 37 项声明，其名称、所属模块、种类及 elaboration 后类型与 v4 冻结记录全部相同；返回顺序不影响比对。
3. v4 原 `Audit.lean` 输出审计 2044 项声明，仅允许 `propext`、`Classical.choice`、`Quot.sound`。源码检查没有 `sorry`、`admit`、`native_decide` 或自定义公理；未将草稿基线里的占位证明计入交付。
4. 原第一章源码及 vendor 文件与初始快照逐字一致。工具链、`lakefile.toml`、`lake-manifest.json`、`Audit.lean` 未变；v4 外部 checker、Inspect 和 Audit 也与初始程序逐字一致。
5. 交付差异复核：总入口导读现在准确覆盖第一节和第二章当前内容；STATUS 将不必要的选择公理表述改为“不增加连续性假设”；PLAN 记录独立交付快照；任务 JSON 仅增加 README、任务索引和 STATUS 的保护，37 个目标与可编辑证明清单不变。这些调整没有改变数学范围，也没有放宽验收。
6. 最终交付完整运行 `/Users/zheli/科研/AI4MATH/review/char2theta_roots_20261104/trusted-delivery/runs/20261104-215359-fce7af7f/result.json` 为 `VERIFIED`。读取该运行的 `00-inspect-imports.log`、`01-build.log`、`02-inspect-environment.log` 和 `03-audit.log`：所有命令退出 0、无超时，最终导入图包含新模块，审计仍覆盖 2044 项声明且只允许三项标准公理。独立按名称比较最终环境、交付基线和 v4 基线，37 个完整目标记录三者一致；不是仅依赖 `target-comparison.json` 的成功标签。外部 checker、Inspect、Audit 与 v4 逐字一致，新增文档已进入冻结保护。最终七份交付文件指纹再次核对为下表值。

7. `docs/tasks/canonical-roots/VERIFICATION.json`（SHA-256：`491d60284cb04889c80d127f39a2a859f6dd5ab8001112ffdb3942859dee27f0`）已逐项对照原始结果、事件列表、审计日志、两份基线、导入模块数、目标数及七份交付文件指纹，机械摘要与原始证据相符。其提交/推送字段属于操作记录；本审查未对远端操作历史另行审计。

## 交付文件指纹

| 文件 | SHA-256 |
| --- | --- |
| `Char2Theta/Section2/CanonicalRoots.lean` | `daabe7678db3ffff643d3a542c2b3998ff71b80491d93ce587cc449a0d0e03ca` |
| `Char2Theta.lean` | `1d9760a7a76d6ce0d83ae98974dbb8bb3f74b19bb84482f5462c51b1d7ba915a` |
| `README.md` | `c1e4ecc01c297e10c82542ad32c027953da6e12ff036a21c7ec12671c4baf5aa` |
| `harness/tasks.json` | `8db33625639d0360d4275b8c22f444a115ad89b4aa9170af90b1e2d4ae971e47` |
| `harness/tasks/canonical-roots.json` | `2e1ddae58d109eaa769dbe4158c2e0222d252243ea9c20e7198b0f65c335ca14` |
| `docs/tasks/canonical-roots/PLAN.md` | `8eb33cf8c92311598a64f053f8c9ef05297d920dd0c9b9ae4a9b0f082b41a8cb` |
| `docs/tasks/canonical-roots/STATUS.md` | `d72e2e82cd659720410e04a7c42b7200dc2207fbc4260c4ba0c4dbd09d5ea31e` |
| `docs/tasks/canonical-roots/VERIFICATION.json` | `491d60284cb04889c80d127f39a2a859f6dd5ab8001112ffdb3942859dee27f0` |
