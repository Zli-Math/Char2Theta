# Pfister 剩余型与 Weil 指数：独立审查报告

审查日期：2026-10-28。审查者为未参与起草的独立 reviewer，采用隔离上下文；未读取主聊天、聊天摘要或作者过程日志，未递归委派，未修改项目源码。

## 版本与范围

原始版本：`/private/tmp/char2theta-pfister-residue-20261028/original`。
被审最终候选：`/private/tmp/char2theta-pfister-residue-20261028/candidate`，包含审查期间修正的 README 第 117 行。
实际交付目录：`/Users/zheli/科研/AI4MATH/Char2Theta`。已逐文件核对实际目录与候选的全部 9 个交付 Lean 文件字节相同；README、任务清单、PLAN、STATUS、工具链、依赖锁和 Audit 亦相同。

主要版本标识（SHA-256）：

| 文件 | SHA-256 |
| --- | --- |
| `Char2Theta/Section1/DyadicPfister.lean` | `4ddac7dc712300b91973e5439a0d4fbd6f5b03095411efd6422cdfeb4b5852c6` |
| `Char2Theta.lean` | `a70af8e36e75f4ebb02e31324cc312296ac97311d3ae8a108facb0ebc0e9ee4b` |
| `README.md` | `d08597fed6661f94747d2e4b4e646bf6af9fc33a79429de142fe6524f5cc4e2f` |
| `harness/tasks/pfister-residue.json` | `aa60548d03fdeff19e08f2fe2edaf0b3bf72967a39e7945a826d4597679118ec` |
| `harness/tasks.json` | `1d687d4e84f67df13fe81becc4cd3d2a5ef0ceaccccb2915adb586aab622e542` |
| `docs/tasks/pfister-residue/PLAN.md` | `4f9849a07e3c4a2bc2fb59a803f4d33a23b26a8b259beef6e1d70d86302b4766` |
| `docs/tasks/pfister-residue/STATUS.md` | `d9fe82dd35de1f829b01e29e0cab46828d5a6a2f74dbc12400e10cfb75b53c6f` |
| `Audit.lean` | `a5b23dbd2e19aba66953d744c0d2cc43a5511f9bce83e7bc94b6545d6185cf31` |

固定版本为 Lean 4.32.0、mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`；实际 mathlib checkout 的 HEAD 与依赖锁一致，工作树无修改。原文 PDF 的 SHA-256 为 `72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc`。

审查覆盖新增文件全部 611 行、入口改动、README 及任务目录的交付说明和验收记录；并核对原有 Weil 指数、导子、整数环、剩余域、各向异性估计、实际交织群和导出核定义。读取并视觉核对 PDF 第 3 页的 §1.3，同时查阅第 4 页的 Fourier／Heisenberg 约定。Mathlib 审查使用固定本地源码。项目为应用形式化项目；mathlib 上游风格建议仅属可选项。

## 总体结论

**优先算术目标通过独立审查。** 对任意 `a,b : Fˣ`，新增定理证明原有振荡积分归一化下的
`γ(⟨1,−a,−b,ab⟩)² = 1`，继而证明 `h(a)=(γ(ax²)/γ(x²))²` 的乘法性、`h(a)²=1`、归一化秩一指数四次方为一、缺陷 cocycle 取值 ±1，以及对角型的平方公式。未发现这些新增定理中的确认数学错误、隐藏假设、循环依赖或对象替换；17 项冻结交付目标均已验证。

**用户的完整目标仍未完成。** 实际 `LocalIntertwiner` 上标量限制为 `c ↦ c²` 的特征，以及实际导出核恰为 `{±1}` 的结论均未实现。这是确认的交付范围缺口，并非本次已完成证明的错误。现有 README、STATUS 与任务清单如实保留了这一边界，不能把本报告理解为 §1.3、二重覆盖或完整 Weil 表示已经完成。

## 实质数学审查

1. **有限域与特征 2（第 22–72、205–256 行）。** 有限域维数界使用 Chevalley–Warning 的次数小于变量数条件：各向异性使零点集仅有原点，与特征整除零点数矛盾。`QuadraticMap.toBilin` 在固定 mathlib 中是有序基对应的三角双线性型，明确适用于特征 2。剩余型由该矩阵逐项降模构造；对角项为 `Q(vᵢ)`、上三角项为未除以 2 的极化值。代码验证了所有整数坐标提升的值相容性，没有将特征 2 的二次型错误地替换为对称极化型。

2. **整数格与两层剩余型（第 77–396 行）。** `L={x | ‖Q(x)‖≤1}` 的加法封闭由既有各向异性非阿基米德估计得出。经缩小基向量，极化配对把 `L` 单射到有限自由整数模；单射性用原域特征零的 `2Q(x)`，不在剩余域取消 2。结合整数环的既有 Noetherian／DVR 性质得到有限生成格与维数。第一剩余型零点集 `N` 的加法封闭由提升和范数不等式证明，其补空间上的限制各向异性。对 `N` 的基提升后，把原型除以一个均匀化元得到第二剩余型；其零点迫使提升 `z` 满足 `Q(z)∈π²𝒪`，从而 `z/π∈L`、原坐标模 π 为零，最终由剩余基的独立性得零向量。两层均由有限域界控制为至多 2，得到原域维数至多 4。此处没有误用在剩余特征 2 下不成立的对角分解步骤。

3. **表示 −1 与反号等距（第 398–511 行）。** 各向异性分支通过五维 `Q⊥⟨1⟩` 的非平凡零点构造 `Q` 对 −1 的表示，并证明末坐标非零；各向同性分支使用原有非退化极化映射，故覆盖全部单位系数。四元数范数直接核对为 `⟨1,−a,−b,ab⟩`；范数 −1 的元素 `u` 左乘逆为 `−star u`，无须假定四元数代数为除环。由范数乘法得到 `D.congr e = D.neg`，再应用既有换元不变性及 `γ(D)γ(−D)=1`，证明所需平方等式。

4. **最终假设与归一化（第 459–521 行）。** 独立打印最终类型确认：Pfister 定理只保留既定有限 dyadic 扩张、相容赋范结构、四维 Borel 结构及原导子条件，没有各向异性、分裂性、未分歧性或额外算术条件。`Fˣ` 是原域全部非零元素，不是整数环单位。`rankOneWeilSquare_mul` 不携带四维可测实例作为输入，证明内部使用标准 Borel 结构。`localWeilIndex`、`normalizedRankOneWeilIndex`、`HasConductorFour` 及既有分析模块未修改，仍使用原振荡积分与 `ψ(2x·y)` 约定。

5. **后续封装（第 531–608 行）。** `rankOneWeilSquareHom` 的单位圆值和乘法性分别从已证模长与乘法公式得到；平方类不变性导出阶数约束，不能误读为 `h(a)` 恒等于 1。对角型公式保留维数因子 `γ(⟨1⟩)^(2n)` 和系数乘积，包含 `n=0`。`linearChangeWeilSquare` 精确等于 `h ∘ det`，定义域确为线性换元群；源码与交付说明均未把它标作实际交织群上的特征。

原文 §1.3 本身规定 dyadic 域、导子、正秩、二重覆盖和真表示，并不写出本次 Pfister 证明链；本次新增是实现用户指定目标的算术前置论证，未发现对原文对象或约定的背离。

## 按严重性列出的发现

### P1：确认的未完成要求——全交织群特征与导出核

- **位置：** `DyadicPfister.lean:532`、`:601`；原有 `DyadicWeil.lean:3579`；`docs/tasks/pfister-residue/STATUS.md:41–48`；`harness/tasks.json:104–114`。
- **证据：** 新增同态的定义域分别为 `Fˣ` 和线性自同构群；新增文件中没有 `LocalIntertwiner →* unitary ℂ` 的构造或其标量限制公式。原有导出核定理只给出某个单位圆标量，未约束其平方，亦未证明 −Id 位于导出群。
- **影响：** 无法由本批代码推出实际导出核包含于 `{±1}`，更无法推出核恰为 `{±1}`。秩一系数上的 ±1 cocycle 不能替代对实际群复合关系的验证。
- **建议：** 后续在原有实际交织群上构造该特征并验证 `χ(localIntertwinerScalar c)=c²`，由交换子在交换目标群中映为 1 得到导出核上界，再在原文的 `n≥1` 范围证明非平凡核元 −Id。原文已经要求正秩；不应将“核恰为两元素”无条件推广到 `n=0`。在这些步骤完成前，继续将完整任务标记为未完成。

### P2：已修复并复核的文档不一致

- **位置：** `README.md:117`。
- **初次证据：** 该行曾称“四次单位根结论…仍待证明”，与新增 `normalizedRankOneWeilIndex_pow_four` 及同页第 114 行冲突。
- **修复与复核：** 最终文本已改为四次单位根和 ±1 缺陷均已证明、Hilbert 符号识别尚未完成；与第 555、570 行定理及原有定义一致。实际目录与候选修订相同。该问题已关闭。

### P3：可选文字改善

- **位置：** `DyadicPfister.lean:95`。
- **证据与影响：** 英文注释 “The value unit ball is finite and spans …” 中的 “finite” 可被误读为集合有限；定理实际证明的是整数模有限生成。Lean 陈述本身准确，不影响证明。
- **建议：** 下次允许修订文档契约时可写为 “finitely generated over the integers and spans …”。这不是验收阻塞项，不要求为此改动冻结基线。

除此以外，未发现确认的新增证明错误，也没有需要列为未验证数学疑虑的具体问题。新增部分的记号、中文模块导读与英文声明注释延续现有风格；各辅助结论承担不同证明步骤，未发现影响阅读的实质重复。审查未要求全局重排或 golf。

## 独立验证证据

reviewer 在候选目录直接运行外部快照，未使用候选脚本自报的成功状态：

```text
PATH=/Users/zheli/.elan/bin:$PATH python3 \
  /private/tmp/char2theta-pfister-residue-20261028/trusted-v3/checker.py check \
  --root /private/tmp/char2theta-pfister-residue-20261028/candidate \
  --state /private/tmp/char2theta-pfister-residue-20261028/trusted-v3
```

独立运行结果：`trusted-v3/runs/20261028-135405-85ae9a39/result.json`，状态 `VERIFIED`，所有阶段均退出 0、无超时。

| 检查 | 结果及边界 |
| --- | --- |
| 陈述、定义、上下文与受保护文件 | 通过相对 v3 外部基线的契约检查；只有明确列出的证明体可变。原有 Lean 主题模块和 Audit 相对原始快照无改动。 |
| 静态导入与源码覆盖 | 通过，共 9 个交付模块，含总入口。 |
| 项目构建 | `lake build` 通过。 |
| 最终环境与类型 | 17 个目标均存在于指定模块，展开后的类型与外部冻结类型一致。 |
| 公理审计 | 原 Audit 遍历 1,757 个项目声明，含私有及生成声明；仅允许 `propext`、`Classical.choice`、`Quot.sound`。未发现 `sorryAx` 或自定义公理。 |
| 独立文件重编译 | 另行 `lake env lean Char2Theta/Section1/DyadicPfister.lean` 通过，无输出诊断。 |
| 关键类型与公理抽查 | 独立临时文件打印有限域界、Pfister、乘法性及两个同态类型；Pfister 和秩一同态的公理依赖为上述三个标准公理。输出保存在 reviewer 的 `types-and-axioms.txt`。 |

另已读取实际交付目录外部验收的原始 `result.json` 和 audit 输出：
`/Users/zheli/科研/AI4MATH/review/char2theta_pfister_residue_20261028/trusted-final/runs/20261028-135557-c50f7da4/result.json`。
该运行亦为 `VERIFIED`，构建、最终环境和 1,757 声明审计通过；本 reviewer 没有在实际目录再启动一次相同完整检查，而是独立复核了其原始输出和所有交付源码的字节一致性。

v3 外部基线 SHA-256 为 `7993682a0db1225e6a54da1127494511df04e4f4c312c2a5fd817f621b7781d9`；checker 为 `4b2204c077dc971257b9b86e2a6e7ba479b2593fa60e60c79217b9732ce46758`。检查器的类型／公理保证与上述数学语义审查分别进行；新任务基线的成功本身并不证明用户全目标已覆盖。

## 验证边界与交付状态

没有可用的 Lean LSP 工具，因此本 reviewer 使用固定工具链的文件编译、项目构建、环境打印和外部审计；未依赖作者的 LSP 过程日志。构建使用现有依赖缓存，未从头重建整个 Lean/mathlib 工具链。对旧分析模块仅复核新增结论实际依赖的定义、接口和关键局部证明，未把本次审查表述为对旧项目全部数学内容重新独立证明。

本报告确认已列出的新增算术成果和机器验证；不认证尚未构造的全群平方特征、核精确等式、规范提升识别、完整 `ωψ` 或 `τ_L`。README 的确认错误已修复并重新核对；仍有上述总目标范围缺口和一个非阻塞的注释建议。
