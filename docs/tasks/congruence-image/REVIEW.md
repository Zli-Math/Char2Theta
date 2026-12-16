# 定理 3.2 模二同余像：独立审查报告

审查日期：2026-11-07。报告状态：定稿；数学、文档、候选及实际交付路径的机械证据复核完成。

## 版本、范围与独立性

- 原始项目：`/private/tmp/char2theta-congruence-image-20261107/original`；交付证据目录的 `original/` 保留原始快照。
- 候选项目：`/private/tmp/char2theta-congruence-image-20261107/candidate`。
- 交付项目：`/Users/zheli/科研/AI4MATH/Char2Theta`。已核对交付与候选的 33 份源码、配置、任务文档及原 PDF，全部字节一致；对应证据目录为 `/Users/zheli/科研/AI4MATH/review/char2theta_congruence_image_20261107`。
- 原文：`docs/Char2Theta.pdf`，2026-10-09 版；重点为 PDF 第 7–8 页定理 3.2，另核对第 3 页 §1.3 的导子、同余层和 `n≥1` 约定。
- 核心审查文件：`Char2Theta/Section3/CongruenceImage.lean`，全部 1066 行、47 项 theorem、9 项定义；同时审查总入口、README 的增量、两份任务清单及 `docs/tasks/congruence-image/` 下的 PLAN、FORMALIZATION、STATUS，最终复核 VERIFICATION.json。
- 上下文核查包括原 `tauL`、`metaplecticKlevel`、整数投影和二符号核，原 Heisenberg 格表示及有限 Pauli 算子，平方伴随像，以及第二章的拉回环和局部环辛群生成结果。未对全部未修改的既有证明重新开展逐行审查。
- reviewer 未参与撰写，以隔离上下文启动，未读取主代理对话或历史，未递归委派；未修改候选或原始源码。按项目 `char2theta-proof` 的只读审查流程执行，批量范围为本次变更及必要依赖。项目检测为 `other-lean`、上游贡献意图 `unknown`，mathlib 风格层按 `default` 仅作建议。

审查版 SHA-256：

| 文件 | SHA-256 |
|---|---|
| `Char2Theta/Section3/CongruenceImage.lean` | `134444a1f16e99f9d60861a578e5c8d38065c61b777a75557adea33a19eb5361` |
| `Char2Theta.lean` | `440df9bb67b7adb48948a3f44972e33e1e558c7936fbb8ab9f59b173438ca064` |
| `README.md` | `22c95c0b0b07f8590c713cfdc168f1ab6836a5e849e3d903e27dc2d6e442aaff` |
| `harness/tasks.json` | `03fa0777e90a89d0be2eebf214a8836c0bf6c7534c51dfe6ee7180a9e01fc792` |
| `harness/tasks/congruence-image.json` | `11af18fd9ff4e3ade9faaaf593b60b967d4035be25a52e744299d2997657fce8` |
| `docs/tasks/congruence-image/FORMALIZATION.md` | `1a9cba4c90ba67cca00730e643c634c8b5bbb49fa182885b0f3749717961ef8b` |
| `docs/tasks/congruence-image/PLAN.md` | `5c664cc102febb04f5abc06a35b3d67cc578300a76f171c9166cb8fc1f0914cf` |
| `docs/tasks/congruence-image/STATUS.md` | `33701f28de46d5a78a90274f475f284cd254400dcc1575ad47036f1dfa9b1a80` |
| `docs/tasks/congruence-image/VERIFICATION.json` | `351986582abd0954539cb538d6aaf86ba9cbf8f1906406446f996210dd1fed19` |
| `docs/Char2Theta.pdf` | `72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc` |

## 总体结论

在本次要求的实际像识别和分歧奇偶标量交集范围内，未发现确认的数学错误、漏证、额外数学假设、实际对象替换或文档范围夸大。候选证明的是原 `tauL` 下原 `metaplecticKlevel ... 2` 的像，且通过已证明的生成群等式识别为原文的 `P_J`。标量结论同时包含必要性和充分性。

这一结论不把定理 3.2 的阶数公式、定理 3.3 的整个 Weil 像中心或后续分解算作已完成；交付文档已明确作此区分。最终候选及实际交付路径的完整验收均已通过，交付源码与实质审查版本字节一致，最终验证记录与冻结验收产物相符。在列明范围及验证边界内，独立审查完成，无遗留确认问题。

## 实质审查依据

| 位置 | 核查内容与结果 |
|---|---|
| `CongruenceImage.lean:28–79`、`:88–183` | 缩放 Heisenberg 子群使用原交替乘法，`p²∈C` 足以保证封闭。偶分歧取 `C=2𝒪`、奇分歧取 `C=𝒪` 与 `p=ϖ^⌊e/2⌋` 相容。奇分歧非零平方和导子非退化性推导四阶相位，没有假设所需相位预先存在。 |
| `CongruenceImage.lean:193–231`、`:241–467` | 中心相位的上界和满射分别证明；`latticePauliX_finite`、`latticePauliZ_finite` 将整数代表元定义接回原有限算子。标准形保留 `t+u·v` 的中心修正，`pauliJ_eq_closure` 明确证明与原文生成群相等，因此 `pauliJ` 并非仅凭命名代替目标。标量交集通过常值函数在平移标签处取值核实，未将一般 Pauli 算子误认作标量。 |
| `CongruenceImage.lean:471–536`、`:1028–1036` | `latticeWeilLevelTwoOperators` 是原约化核在原格表示下的子群像；`mem_metaplecticReductionTwo_ker` 接回原 `metaplecticKlevel`，末端定理直接陈述其像等式。`tauL_heisenberg_conjugate` 沿既有实际协变接口工作，未更换表示或仅证明抽象同构。 |
| `CongruenceImage.lean:538–656`、`:667–819` | 两类模二长根确实属于约化核，平方伴随像 `im T=J` 实现全部标签。覆盖核给出 `-I`；奇分歧使用实际共轭公式中的 `ψ(ab²)`，消去已在像中的平移和调制后得到本原四次单位根，再得到全部 `μ₄`。此处使用的正规性来自原约化核，不依赖待证等式。 |
| `CongruenceImage.lean:822–1020` | 反向包含先证明 `P_J` 受全部积分 Weil 算子正规化，再取其原像的商。辅助比较引理中的 `hlong`、`hshort` 条件在最终证明内均已建立。拉回环记录模二相同的两套矩阵，复用既有局部环辛生成定理；二符号核已落入商掉的子群，所以从存在某对等作用提升推出任意原模二核元素均落入 `P_J`。没有遗留生成性、投影满射性或标量界作为最终假设。 |
| `CongruenceImage.lean:1023–1061` | 两个包含合成实际像等式；偶数分支是 `z=1 ∨ z=-1`，奇数分支是 `z∈rootsOfUnity 4 ℂ`。`0<n` 与原文第 3 页 `n≥1` 一致；`¬Even e` 在自然数分歧指数上恰为奇数。其余局部域、范数及 Borel 结构沿用既有实际表示接口，导子仍为原式 (1.2)。 |
| `README.md:178–182`、任务清单末两项、三份任务文档 | 完成范围与上述 Lean 结论一致，说明了与原文 Hilbert 符号／迹路线的区别，保留未完成的阶数、整个 Weil 像中心、核秩与分解。导读、术语及记号与项目上下文连续，未见需要修正的冗余或可读性问题。 |

未修改的原接口核查位置包括 `Section1/DyadicCharacter.lean:117`，`Section1/DyadicTopology.lean:868–887,973`，`Section2/LevelFour.lean:106,144,184,304`，以及 `Section3/Heisenberg.lean:1040,1047,1417,1613`。`HasConductorFour` 使用整个 `a𝒪` 的湮灭条件，而非错误地将加法特征的点核等同于 `4𝒪`。

## 按严重性列出的发现

### 确认问题

无 P0、P1、P2 或需修复的 P3 发现。没有确认问题需要主代理修改后复核。

### 未验证疑虑

没有尚待解决的数学疑虑或本轮机械验收缺项。未覆盖的后续数学结论及未独立重演的开发过程列于“验证边界”，不将其计为本轮完成内容。

### 可选改善（mathlib 风格建议）

无必须提出的改动。模块以现有项目的命名、中文导读和英文声明说明组织；未引入新的全局实例或未经说明的 simp 属性。全部 Lean 源行不超过 100 字符。自动 golf 扫描的 18 项候选主要是 `by exact` 包装、`apply` 链及分支压缩，未发现值得以可读性或稳定性为代价修改的实质问题，不将这些启发式结果作为发现。

## 机械核查记录

- reviewer 独立执行 `lake env lean Char2Theta/Section3/CongruenceImage.lean`：退出码 0，无诊断输出。
- reviewer 独立执行项目 wrapper 下的 sorry analyzer：扫描 1 文件、失败 0、`total_count=0`。
- 比较原始项目与候选：原有 Lean 文件除总入口外保持字节一致；只新增 `CongruenceImage.lean`。总入口的变更是末端导入及对应导读。`AGENTS.md`、工具链、依赖锁、`Audit.lean`、checker、Inspect 和 proof skill 与原始项目一致。
- 冻结快照 01–04 的目标数依次为 11、10、35、49；其 checker、Inspect、Audit 哈希一致。最终快照 05 与快照 04 比较：仅移除 `heisenberg_scaled_factor`、`residueIdealLayer_half_square_even` 两个本轮辅助目标，其余 47 项目标记录（含 elaboration 后的类型）逐项相同，无新增目标，信任文件哈希未改变。快照 05 的 `baseline.json` SHA-256 为 `d7b1c9763946a662ac4ac87ad9d05e2f4e191ec34df8d7cf34cf20268f3b6feb`。
- 对保存的 `proved-04.lean` 与实际交付文件作逐字节 diff：变更只有模块导读及上述两项辅助引理的删除，其余 47 项声明和证明体没有改变，与 VERIFICATION.json 的精简记录相符。
- reviewer 当前会话无 Lean LSP 工具，故使用命令行降级。一次在最终模块导出完成前尝试导入检查，因目标 `.olean` 尚未生成而未完成；导出完成后重试通过。独立 `#check` 确认原同余像等式及两个奇偶分支的完整接口无额外假设；三项独立 `#print axioms` 均只列 `propext`、`Classical.choice`、`Quot.sound`。

候选完整验收记录：`/private/tmp/char2theta-congruence-image-20261107/baseline-05/runs/20261107-044412-e5adbf2c/result.json`，SHA-256 为 `b003e2ea75ec421654886f1a96be176203ac1a89a22e758e3fc134151e408d3d`。reviewer 直接读取冻结 checker、结果及审计日志，状态为 `VERIFIED`，`error=null`，所有外部命令退出码为 0、无超时。不是只依据候选自己写的状态说明。

实际交付完整验收记录：`/Users/zheli/科研/AI4MATH/review/char2theta_congruence_image_20261107/trusted-delivery/runs/20261107-045424-ab5876b3/result.json`，SHA-256 为 `3622f4d02ddcb410e8e22174f7f5b58531ccfa9219704f341bbc1df8734e5b40`。状态为 `VERIFIED`，根目录是实际交付路径，`error=null`，所有外部命令退出码为 0、无超时。该快照的 `baseline.json` SHA-256 为 `819d476c5074bed87df79b1e0f82dcf89f508a2f19fb994ca7acaa6e17dd6481`；其 47 个目标记录与候选快照完全一致。reviewer 另解析最终 `inspect-environment` 原始日志，将全部 47 项声明记录与该快照逐项比较，未发现差异。

| 验收项 | 候选结果 | 实际交付结果 |
|---|---|---|
| 陈述、定义、上下文及受保护文件契约 | 完整 `all` 检查通过 | 完整 `all` 检查通过 |
| 静态源文件与总入口导入覆盖 | 通过 | 通过；18 个项目模块 |
| `lake build` | 退出码 0 | 退出码 0 |
| 最终环境模块、47 个目标及类型覆盖 | 通过 | 通过，另与原始环境日志逐项核对 |
| 冻结的原 `Audit.lean` | 退出码 0；2661 个声明 | 退出码 0；2661 个声明 |

两次 Audit 均覆盖私有及生成的项目声明，仅允许 `propext`、`Classical.choice`、`Quot.sound`。实际路径的冻结 checker、Inspect、Audit 与候选快照及原项目对应文件一致。`.harness/active.json` 指向上述 `trusted-delivery`，但审查读取的是明确指定的外部快照及日志，并未将该便利指针作为信任根。

最终 VERIFICATION.json 的 8 项交付文件哈希全部与实际文件一致；其完整阶段数组与原始 `result.json` 的 `events` 完全相同，两份完整结果的 SHA-256 均匹配。47 项目标、18 个项目模块、2661 个审计声明及“仅契约阶段通过”的单独标记均正确。记录中的 Git HEAD 与实际 `git rev-parse HEAD` 一致。LSP 原始记录末项为完整、成功、无超时且零诊断的结果，与其摘要相符；这些过程记录没有代替完整构建及原公理审计。

本报告定稿后由主代理原样复制至项目及外部证据目录。该复制尚不属于 reviewer 已观察的动作；应以 reviewer 最终回复给出的报告 SHA-256 校验副本，避免交付早期草稿。

## 验证边界

原文第 3、7、8 页经过文本及页面图像核对；PDF 文本提取器提示缺少部分字体解析依赖，关键记号通过页面图像确认。未检索或单独验证原文引用文献中的 Hilbert 符号公式，因为本次证明未使用那条路线。

本审查不把通常的 Lean 内核／mathlib 信任基础替换为从零验证；构建使用固定工具链和既有依赖缓存，未从源代码重建 mathlib。冻结目录由同一系统账号持有，哈希和契约检查不构成抵御同账号恶意篡改的隔离环境。reviewer 独立运行了上述文件编译、接口及公理查询，并核查两次完整验收的原始产物；未另行第三次执行相同完整验收。LSP 开发、进程关闭、性能诊断及提交／推送的全过程未独立重演，未将这些过程性声明作为数学正确性的证据。
