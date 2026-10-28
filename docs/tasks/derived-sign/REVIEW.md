# §1.3 正秩导出群精确二符号核：独立审查报告

审查日期：2026-10-28。审查者为未参与编写、以隔离上下文启动的 reviewer；未继续委派。只读取任务要求、原始与候选代码/文档、原 PDF、固定 mathlib、工作流要求及外部机械验收资料；未读取本次作者对话、writer 脚本、LSP 过程日志或旧审查结论。

## 版本与范围

- 原始版本：`/private/tmp/char2theta-derived-sign-20261028/original`。
- 受审候选：`/private/tmp/char2theta-derived-sign-20261028/candidate`。
- 固定版本：`derived-sign-20261028-v6`，由 `docs/tasks/derived-sign/REVIEW_TARGET.sha256.json` 标识；清单本身 SHA-256 为 `5db3ca5370dfe6ad473d3a08573e3e40b0f0fba5fcf5ce2e659c969a4be99988`。已逐项重新计算，清单七个文件全部匹配。
- 原文：`docs/Char2Theta.pdf`，PDF 第 2–3 页，重点为第 3 页 §1.3；已提取正文并渲染查看第 3 页。PDF SHA-256 为 `72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc`，与原始版本一致。
- Lean：`leanprover/lean4:v4.32.0`；mathlib 实际提交与锁文件均为 `81a5d257c8e410db227a6665ed08f64fea08e997`。
- 审查范围：两个 Lean 文件的全部新增定义与证明（23 个目标定理、3 个定义），在相关文件、原始定义、导入及依赖定理上下文中审查；另核对 README 本轮覆盖范围、任务清单，以及实际交付的 PLAN、STATUS 的客观数学陈述和版本说明；不采用其中的作者自评作为正确性证据。
- 工作模式：只读、batch、changed；采用项目 `char2theta-proof` 和 Lean review 工作流，mathlib 上游风格仅作建议性标准。当前工具集中没有 Lean LSP 工具，独立检查降级为项目根目录下 `lake env lean`。

| 文件 | SHA-256 |
| --- | --- |
| `Char2Theta/Section1/DyadicPfister.lean` | `1bb90562650a7d6ff92397712003334246fcfada27aad261c58598f2500db196` |
| `Char2Theta/Section1/DyadicMetaplectic.lean` | `2ef587b64a3e2bd07f5d4a390ab7cc3221b28a98d64520cf8fd89eadad146581` |
| `README.md` | `83c939ce0054a4c383ae4bf0b2a0ba04b489c283956e9a889c168ce1b1596870` |
| `harness/tasks.json` | `329e3e1e9ec4430363f638e03849ad8c40ead6d928671e54be5d9e30b4aac494` |
| `harness/tasks/derived-sign.json` | `0d5e4bf6858af03afde85d0883cdbfad1ab5957490f7323e107ae8fa66729fad` |
| `docs/tasks/derived-sign/PLAN.md` | `b74db4274397623eb03130ba1e04578df2e2f97c15f2d308c002cc5e5a6542f5` |
| `docs/tasks/derived-sign/STATUS.md` | `13cacda323bee54b0964ac31a424e1032cfa300f628b6bddd7eb0eb97055ecf1` |

## 总评与发现分级

**候选及实际交付版本在本轮目标范围内通过独立审查。未发现需修正的数学错误、缺失条件、对象替换、循环论证、额外公理或未完成证明。** 对任意有限 dyadic 扩张、原导子条件的加法特征，以及正辛秩，负恒等标量属于原实际交织群的原导出子群；既有满射、中心性及核包含结果与新增反向包含合起来，确实给出向完整辛群的二元素中心扩张，非平凡核元在原完整 L² 上作用为负恒等。

- **严重/主要/一般确认错误：无。** 因而没有需要列明位置、影响及修正方案的阻断项。
- **未核实疑虑：没有发现具体、具有反证依据而尚未解决的疑虑。** 验证边界另列于下文；不把未重证的全部既有数学内容伪报为错误。
- **可选改进：无必须落实的建议。** 新增长证明分为有实际用途的有限域、积分、秩一与群论引理；未发现应为本任务删改的冗余论证。保持已有记号和风格比全面改名或 golf 更合适。

本结论同时覆盖固定候选与下述内容完全一致的实际交付版本；落盘后的验收和独立复核均已完成，记录见末节。

## 实质数学核对

### 1. 原文条件及实际对象

原文第 3 页明确要求 `F/ℚ₂` 有限、`n≥1`，并以 `{a : ψ(aO)=1}=4O` 给导子条件。新增最终结论仅要求原 `NormedField`、相容 `NormedAlgebra ℚ_[2] F`、`FiniteDimensional`、Borel 可测结构和同一 `HasConductorFour`，正秩写作 `0<n`。没有不分歧、特殊剩余次数、选定特征、额外各向异性等最终假设。二元各向异性参数与 uniformizer 均在证明内部由已有局部域结构取得；低秩辅助可测结构取 Borel，没有额外存在假设。

原 `DyadicWeil.lean` 与原始快照逐字节相同，SHA-256 为 `4b971ec3101c4633fafced531566f5bffdef8bfa0275c6b89ad0304f0bd666a1`。已核对其中：

- 2340–2365 行：`LocalIntertwiner` 是满足原 Heisenberg 协变关系的实际辛矩阵/完整 L² 酉算子对，投影为第一分量。
- 2438–2502 行：标量嵌入是 `(1,c·Id)`，具有单射性与中心性；`localIntertwinerDerived` 定义恰为该原群的 `commutator`，导出投影/算子作用只是原同态的限制。
- 2970–2992 行：既有投影满射到 `K F n`；这里 `K F n` 是 `Matrix.symplecticGroup (Fin n) F`（见 `DyadicLatticeModel.lean:42`），并非整数辛群、有限商或生成子群。
- 3566–3598 行：既有核标量性及导出核中心性仍作用于上述对象。

本轮仅新增二元线性换元、该换元下的二次型资料和负核元 `derivedIntertwinerEpsilon` 三个定义，没有重定义群、投影、核、Weil 指数或导子。

### 2. 有限域负 Gauss 和

`DyadicPfister.lean:78–124`：Artin–Schreier 映射 `t↦t²+t` 在特征二中将 `0,1` 送到同一值，所以在有限域上不满射，得到所需参数。Gauss 和证明先处理 `y=0`，再对 `y≠0` 换元 `x=ty`，利用 Frobenius 置换、非平凡加法特征总和为零及每个 `t²+t+c≠0`，得到每个 `t` 对非零 `y` 的和为 `−1`，最终确为 `−|k|`。该证明只要求加法特征非平凡；不误用奇特征的二次特征公式。

复用了固定 mathlib 的 `Finite.injective_iff_surjective`、`frobeniusEquiv`、`Equiv.sum_comp`、`AddChar.sum_eq_zero_of_ne_one`，无需新建有限域或特征理论。未发现可直接替代整段特征二二元求值的现成定理。

### 3. 积分与 Fourier 归一化

`DyadicPfister.lean:130–185` 的剩余平均公式用原 Haar 测度的平移不变性求和，因子是剩余向量空间的基数，而非误用一维 `q`。辅助函数有紧支撑，逐项积分成立。

`DyadicPfister.lean:202–246` 定义的换元为 `(x,y)↦(x+y/2,y/2)`，故二元型为

`Q_{a,s}(x,y)=s(x²+xy+(1−a)y²/4)`，

对偶型为

`Q∨_{a,s}(x,y)=((a−1)x²+4xy−4y²)/(sa)`。

已人工核对逆极化矩阵，交叉项和因子 `4` 正确；`a,s` 均为单位，非退化性来自原 `LocalQuadraticDatum`。

`DyadicPfister.lean:297–355` 保留原正号 Fourier 核 `ψ(2x·y)`，先得到 `𝓕(1_{2Oⁿ})=μ(2Oⁿ)·1_{Oⁿ}`，再将原 Gaussian 分布对偶公式应用于该 delta。假设正是对偶相位在 `2Oⁿ` 上平凡；消去同一非零 Haar 因子后，原稳定 Gaussian 积分等于 `Oⁿ` 上积分。没有将非绝对可积的全空间相位当成普通 Bochner 积分。

`DyadicPfister.lean:360–521`：取 `a=1−4c` 为整数单位。`s=4` 或 `4/ϖ` 时，对偶型在 `2O²` 上取值于 `4O`；相位平凡来自原导子条件。后一相位下降为 `χ(z̄)=ψ(4z/ϖ)`，且该剩余特征非平凡，否则导子条件将迫使 uniformizer 可逆。剩余平均精确给出 `q² C=μ(O²)(−q)`，即 `C=−μ(O²)/q`。正体积和正 `q` 保证归一化 `C/‖C‖=−1`；`s=4` 则得到 `+1`。这使用了原 `localWeilIndex_eq_div_norm`，没有擅自替换未归一化积分或引入任意相位。

### 4. 原秩一缺陷确实取到负一

`DyadicPfister.lean:525–579`：原换元不变性和对角乘法性把二元指数写成 `g(s)g(−sa)`。平方不变性将 `4` 消去，将 `4/ϖ` 改成 `ϖ`；正负系数的共轭/双曲消去给出 `g(a)=g(1)`、`g(ϖ)=−g(aϖ)`。因此原 `rankOneWeilDefect` 的值恰为 `−1`。所有除数非零均由模长为一保证。这里构造的是既有归一化秩一指数的实际缺陷，没有把 Hilbert 符号性质作为新增前提。

### 5. 从 Gaussian 关系到原导出群

`DyadicMetaplectic.lean:968–1039`：在原群交换化中，已有上根提升属于交换子群，故 Gaussian Bruhat 关系化为

`[scalar γ(D)]·[D_{B⁻¹}]=[Fourier]³=[scalar γ(q)]`。

标准型的极化为恒等；线性换元使用原拉回乘法约定。对角系数的线性变换相乘产生逐坐标乘积，所以缺陷

`γ(a)γ(b)/(γ(ab)γ(q))`

的标量在交换化中为一。通过 mathlib `Abelianization.ker_of` 得到原交换子群成员关系，未用平方特征核去替换导出群。

`DyadicMetaplectic.lean:1042–1096`：只更新一个对角坐标后，原对角乘法性将指数比精确约成秩一归一化指数。`0<n` 仅用于取得该坐标。嵌入后所有其余坐标和标准型指数因子准确抵消，故实际标量恰为 `−1`，得到原导出群的负恒等元。

`DyadicMetaplectic.lean:1101–1165`：将反向包含与既有平方特征核约束、核标量性结合，得到恰好两符号；负元不等于单位元使用原标量嵌入的单射性，完整 L² 作用直接归约为 `(-1) • u = -u`。没有把集合 `{1,ε}` 中的两项未经区分就称为两元素。

### 6. 零秩边界与覆盖范围

最终归属、精确核、`ε` 及其作用结论全部保留 `0<n`。reviewer 额外独立证明：`n=0` 时完整辛群平凡，原交织群全为中心标量，因而原导出群是 `⊥`，负标量不属于其中。两项边界证明已由 Lean 检查通过；正秩条件不是多余装饰。

README 将所得结果限定为代数上的二元素中心扩张，并明确保留拓扑覆盖性质、规范提升完整识别、原文 `ωψ`/`τ_L` 统一接口和 `K`-type 等未完成内容。没有据本轮核定理宣称 §1.3 整体完成。

### 7. 交付说明与版本记录

已核对 PLAN 与 STATUS。PLAN 记载的 v1–v6 目标数依次为 2、6、10、14、23、23，与六个外部快照的目标及可编辑证明清单一致。各版本新增声明的名称和主题相符，v6 没有增减目标；二元型代数及对偶整性定理删除有限维实例的说明与对应源码相符。STATUS 的有限域求值、导子剩余特征、Gaussian 截断、负秩一缺陷和实际群精确核叙述均与上述证明链一致，并明确正秩及尚未完成的主题。其增量 LSP 过程自述不作为本审查正确性证据；本报告使用可独立核对的最终源码、冻结目标和完整验收。

## 机械验证及独立检查

1. 读取并核对外部受信执行器 `/private/tmp/char2theta-derived-sign-20261028/trusted-v6/checker.py` 的完整检查流程与原始运行记录 `runs/20261028-163028-f64a8c54/`。其 `result.json` 是 `VERIFIED`，不是单阶段 `STAGE_PASSED`。陈述/定义契约、静态导入覆盖、`lake build`、最终 23 目标及类型覆盖、原 `Audit.lean` 都属于该完整流程；外部日志所列子进程均退出 0，未超时。
2. 构建完整通过 3730 jobs；仅重放了既有 `DyadicWeil.lean:4673` 的 unused-section-variable 警告。新代码无新增构建警告。
3. `03-audit.log` 记录审计 1864 个项目声明（含 private/generated），只允许 `propext`、`Classical.choice`、`Quot.sound`。原 `Audit.lean`、工具链、依赖锁、根入口、`harness/Inspect.lean`、`scripts/harness.py` 及原 PDF 与原始快照相同；任务清单的本轮增补另行审查。
4. reviewer 自行编写并编译 `review-output/IndependentChecks.lean`，没有改候选源码。该文件以原最小局部域/Borel/导子假设组合检验完整投影的满射、精确二元核、两元不同、中心性和原 L² 作用，并另证零秩导出群平凡及负标量非成员。`lake env lean` 退出 0；三个独立定理的 `#print axioms` 均只有上述三个通常基础公理。输出见 `IndependentChecks.log`。

## 验证边界

- 本轮实质审查覆盖新增证明链及其所用原定义/接口，不重新人工重证整个 1864 声明项目或全部 mathlib。公理审计验证传递依赖，不能替代所有既有数学语义审查。
- 已核对固定 mathlib 提交、版本锁和所用定理；未独立重建整套 mathlib，也未重复冷构建所有依赖。候选完整构建为原项目标准增量构建。
- 没有证明或认证拓扑意义的覆盖映射、与所有文献规范提升的识别、§1.3 全部 Weil/格表示接口或后续章节；这些不在本轮交付目标内。
- 没有提交或推送，没有修改候选源码或原文；没有把作者自评当成独立证据。

## 实际项目交付复核

实际项目根目录：`/Users/zheli/科研/AI4MATH/Char2Theta`。持久证据目录：`/Users/zheli/科研/AI4MATH/review/char2theta_derived_sign_20261028`。

**交付复核完成，通过；没有尚待修复的确认问题。**

1. 在实际项目落盘后重新计算七个受审文件和清单的哈希，并逐字节比较全部项目 Lean 文件，均与固定候选一致。原群、投影、核及测度没有交付时变化。PLAN、STATUS 的客观内容已按本报告第 7 项补充审查。
2. 实际项目外部基线为持久证据目录下 `trusted-final`；执行器与已核对的 v6 执行器相同，根目录正确，目标仍为 23 项。`.harness/active.json` 已指向该实际项目基线。
3. 读取并核对 `trusted-final/runs/20261028-164030-96ceac20/result.json` 及同目录构建、环境、审计日志。结果为完整 `VERIFIED`；各子进程退出 0、没有超时。3730-job 构建通过，1864 项声明通过原公理审计。候选与实际根的 23 项最终环境声明（含类型序列化）完全相同。
4. 在实际项目根目录重新运行 reviewer 的 `IndependentChecks.lean`，退出 0；正秩组合契约、零秩导出群平凡及负标量非成员全部通过，公理仍仅为三个通常基础公理。证据为 `IndependentChecks.actual.log`。首次尝试发生在实际构建尚未完成时，缺少 `DyadicMetaplectic.olean`；该暂时情况已随完整构建和重跑解除，原输出保存在 `IndependentChecks.actual-before-build.log`，不构成最终失败。
5. 实际 `VERIFICATION.json` 中候选/实际两次完整验收引用已与外部原始记录相核对。审查版本的全部核心源码和文档哈希保持上表不变。

本报告由 reviewer 更新至以上实际交付状态。主 agent 只需将本报告及独立检查证据同步至交付目录；无需数学修订或再次证明。
