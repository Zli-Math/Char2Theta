# 独立审查报告：第一章有限群、局部算术、格模型及 Fourier 基础

审查日期：2026-11-07。报告状态：最终交付版人工审查、文档修订复核及机械证据复核完成。

## 版本与范围

实际交付目录为 `/Users/zheli/科研/AI4MATH/Char2Theta`。长期归档目录为
`/Users/zheli/科研/AI4MATH/review/char2theta_global_review_20261107`，下文简称“归档目录”；
其中 `original/` 保存原始项目，`baseline-01/` 保存原始冻结版本，
`trusted-delivery/` 保存交付版外部验收快照。
初审使用 `/private/tmp/char2theta-global-review-20261107/original` 与同级 `candidate`。
最终已独立核对全部 16 个交付数学源码／入口文件与已审候选字节一致；下列文档和
补充读取源码的哈希也逐一匹配。以下均为文件字节的 SHA-256，适用于实际交付版。
主审源码路径的公共前缀为 `Char2Theta/Section1/`。

| 交付文件 | SHA-256 |
|---|---|
| `FiniteBasics.lean` | `4796e11bda7db9bda85974cb5e4cbaee5323ab6b88ed22ccab26c7af68fd2db4` |
| `Clifford.lean` | `b29f084ae8638c65c6d265ed5a1a43b6a74d5642cbad5ee6be6719c91a6728d6` |
| `DyadicArithmetic.lean` | `0ca92d787beafabdc5f6c83b2316374e15ca359fdc9386e79b1adee9415781ba` |
| `DyadicCharacter.lean` | `230771fdded49f581a9973d6c089441c8d73da056b91212f51b8f172f9812f29` |
| `DyadicLatticeModel.lean` | `d9305d345b21dc33f6f351eaf83e3f0fc7c1310fa6362a2281e89ff63f8fdd66` |
| `DyadicFourier.lean` | `369c9f53f423094eb1c546bbf26113c819d9464d80f4045358dfb8a58990bdeb` |
| `Char2Theta.lean` | `0fdb7a6d7c87adf6c417b6108ce98c859e300acc562e244470bd275381fa7b73` |
| `README.md` | `d8b41b437998b0d9321b9e19451bccf8fbb1c61a22fc7f19fc26a9af0358a5f7` |
| `docs/tasks/global-review/COVERAGE.md` | `54c3c0f846a1a2c5580e79e5508e9fc43343a72380e82dbd6c608fd5d7f44f1b` |

前四份源码与原始版字节相同。其余相关原始版 SHA-256 为：

| 原始文件 | SHA-256 |
|---|---|
| `DyadicLatticeModel.lean` | `90acc4d293c300a3258a64d4d367881b0ba9e31ff9fa4e26de436bdac8e0aff9` |
| `DyadicFourier.lean` | `d4504458e7d55f53546fca43f74dd1ba58e35aa97f41dfe6b0c511de833ec93f` |
| `Char2Theta.lean` | `440df9bb67b7adb48948a3f44972e33e1e558c7936fbb8ab9f59b173438ca064` |
| `README.md` | `22c95c0b0b07f8590c713cfdc168f1ab6836a5e849e3d903e27dc2d6e442aaff` |

原文为交付 `docs/Char2Theta.pdf`，SHA-256
`72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc`。
主审论文范围为 PDF 第 2–4 页，即 §§1.1–1.3、式 (2.2) 的基础算子与式 (2.3)。
README 与 COVERAGE 仅审查本范围及删除接口的相关说明，不据此认证全部后续章节。

为判断旧条件性接口是否已被实际构造取代，补充读取了以下文件的相关上下文：

| 文件及读取重点 | SHA-256 |
|---|---|
| `DyadicWeil.lean`：Heisenberg 固定向量刻画、实际积分原像稳定性及限制表示；复核模块说明、满射性及环境标量核 | `5e9c099948eeba1926bf9e39c8d29ed70d95f844dcf6bdab51e89ac7b46ea484` |
| `DyadicTopology.lean`：`tauL`、包含映射、光滑性和 genuine 性 | `747fa8206dd856e7408914dae98899bbfa215604d3c30924c7a386bc2ba209dd` |
| `Section2/CanonicalRoots.lean`：规范根同态、积分成员证明、与三个格根算子的作用公式 | `31f9b07b5af9c2d14171855a1faaeb66c43215eede8a301a345be512426a37cf` |
| `DyadicPfister.lean`：文档修订复核所指 Pfister 平方及秩一乘法性声明 | `1bb90562650a7d6ff92397712003334246fcfada27aad261c58598f2500db196` |
| `DyadicMetaplectic.lean`：文档修订复核所指核二符号约束及正秩非平凡核元声明 | `01bd8ab7382103a6b9344caf4a5d8edf1a604f07c4259a9f352257c161efe7c6` |

## 方法与整体结论

本 reviewer 使用隔离任务上下文，未参与写作，未读取作者自评、既有审查报告或对话总结；未委派审查，未修改候选源码。已读取项目 `AGENTS.md`、`char2theta-proof` 和 Lean 工作流说明，采用只读审查模式。

审查包括原始／候选 diff、原文第 2–4 页文本及实际页面图、定义和关键证明的逐段阅读、后继实际接口的源码核查及哈希比对。有限群部分读取了完整 `FiniteBasics` 和 `Clifford`；算术和特征部分读取了完整 `DyadicArithmetic` 和 `DyadicCharacter`；格与 Fourier 部分重点逐段核查了模型桥接、配对非退化、根算子、积分闭合性、归一化、有限／全空间反演和 Plancherel 的证明链。并非仅比较定理名称或编译状态。

**整体结论：在上述范围内，未发现确认的数学错误、对象替换、额外数学假设、符号／归一化错误，或本轮删除导致论文结论丢失。实际交付版的人工原文忠实性与精简审查通过。另已复核完整外部 checker 的成功记录、实际文件冻结哈希、全部目标类型与模块覆盖及公理审计；机械验收完成。两项结论分别成立，均不表示论文未覆盖部分已完成。**

## 实质核查结果

1. **Pauli 与式 (1.1)。** `FiniteBasics` 保留有序 `X_a Z_b` 的 cocycle `2b·a′`，原文 `H₄` 的 `2x·y′` 则经 `heisenbergEquivPauli` 显式交换坐标。`Clifford` 的 delta、交换关系、矩阵乘法、忠实性与 Hermitian 酉性相容。`Clifford` 确为实际酉矩阵群中 Pauli 像的正规化子，`cliffordScalars` 含全部单位圆。`equation_1_1` 的中间项为该正规化子除以单位圆，右端为完整 mathlib 辛矩阵群；`projectivePauli_eq_mk` 与 `projectiveSymplectic_mk` 核对两箭头。满射性通过中心修正和非零交织算子的酉归一化证明，没有假设辛变换可提升或预设表示等价。

2. **中心二阶／四阶的区别。** `Heisenberg₂.square`、`polar_Q` 保留二次型及极化。中心固定自同构的标签线性等价由自同构本身构造。仅在识别整个中心时使用非退化性；不把它变成论文以外的限制。各向异性二元例外及双曲平面的严格限制例子均有实际证明。四阶中心修正给出向全辛群的满射，没有声称群同态截面存在。

3. **局部算术。** `Integers F` 是 `ℤ₂` 在有限 `ℚ₂` 扩张中的整闭包；DVR、有限剩余域及 `d=ef` 均由该假设推出。`ramificationIndex` 是归一化 DVR 赋值在 2 的值，`valuation_two` 处理其有限性。`R` 与 `A` 始终使用有理整数理想 `(2)`、`(4)`。Witt 比较使用真正的 `TruncatedWittVector 2 2 k`，并通过逆 Frobenius 修正使剩余域约化相容。分歧时非零幂零元和 `A` 与 `𝒪/(ϖ²)` 的不等价分别由赋值及阶数证明。

4. **导子而非点核。** `conductorSet` 的量词为所有 `x∈𝒪`，即 `ψ(ax)=1`，不是仅测试 `ψ(a)`。`hasConductorFour_iff_isPrimitive` 的反向证明不仅处理整数 `a`，还用 valuation-ring 的整数／逆整数分支排除非整数湮灭子。所构造特征先在模四商上本原，再延拓到全域并由开核得到光滑性。`AAddEquivModFour` 仅声称加法同构；`d>1` 的有限核障碍真实传回 `A` 和域特征。

5. **实际格空间及根公式。** `latticeSubmodule` 同时要求格外为零和对所有 `2𝒪ⁿ` 平移不变。`latticeEquivFinite` 的互逆性含格外点，delta 的支撑恰为完整陪集；维数为 `q^(en)`。辛配对保留 `x·y′−x′·y`，通过 `-J` 的矩阵比较接到原辛矩阵群。长根相位为 `ψ(tyᵢ²)`，短根为 `ψ(2tyᵢyⱼ)`，剪切为 `y↦y+tyᵢeⱼ`。`shortRootPhase` 作为乘子可允许相同指标，实际短根接口仍要求 `i≠j`，没有把非根方向当作论文根。

6. **Fourier 归一化。** 有限配对从 (1.2) 推出非退化，适用于分歧情形；核为正号 `ψ(2x·y)`。局部积分在格外的消失由湮灭子论证得到，局部／有限同一性不是输入假设。`N=q^(en)` 时初始计数 Haar 给 `2𝒪ⁿ` 体积 1，随后实际缩放得到 `μ(2𝒪ⁿ)=1/√N`、`μ(𝒪ⁿ)=√N` 和有限系数 `1/√N`。格上反演利用模二反射为恒等；全 Schwartz–Bruhat 空间反演另外使用缩放、平移、紧支撑积分对偶及任意小测试函数，最终为 `f(−x)`。Plancherel 两边使用同一测度。附加 Weil 标量仍保留在 `scaled_localFourierOperator_lattice_eq` 中，未被归一化系数吸收为一。

7. **删除的语义影响。** 原 `DyadicLatticeModel` 删除三份参数表示包装及通用生成元限制接口；原 `DyadicFourier` 删除对该旧接口的专用适配定理。保留的根算子、有限公式、有限／局部 Fourier 等式没有改变。后继 `canonicalDifferenceRoot`、`canonicalLongRoot`、`canonicalShortRoot` 是实际群同态，`tauL_canonical*Root` 接到同一格算子，因此论文根方向的参数群律仍可直接由这些同态和表示群律取得。`localIntertwiner_lattice_stable` 由实际 Heisenberg 固定向量条件证明整个积分原像稳定；`tauL` 是其实际导出群限制并有包含映射。旧接口中作为输入的环境表示、生成性与算子公式不再被当作最终结论的新增假设。删除确实移除了通用 API 名称与任意环境群的抽象包装；它们不是论文专门陈述，不能称为字面 API 兼容，但未发现论文内容损失。

8. **文档连续性。** 当前相关说明正确区分实际对象、基础算子及条件性接口，保留标量与符号说明；README 删除过时的“尚未识别”表述，改指现有规范根作用公式，与已核查源码一致。已从源码确认 `CongruenceImage → Heisenberg → Clifford` 的传递导入链；最终环境覆盖亦已依下列实际日志独立核对。

## 文档修订复核记录

2026-11-07 再次核对当前候选。六个主审源码、总入口与 README 的 SHA-256 均与首次报告相同；上表已更新 COVERAGE 与 DyadicWeil 的当前 SHA。

- `COVERAGE.md` 的 metaplectic 行将导出投影满射性归属改为 `DyadicWeil`，与该文件 2968 行 `derivedIntertwinerProjection_surjective` 的实际声明及剪切生成证明一致。所审第一章基础、格和 Fourier 的对应内容未被弱化。
- `DyadicWeil.lean` 的修订为说明文字及此前已整理的导入，没有更改数学定义、陈述或证明体。复核了 2338 行 `localIntertwinerGroup`、2968 行满射定理、3564 行环境核等于标量像、3586 行导出核中心性及 4747 行实际格限制表示的上下文；更新后的说明准确区分环境单位圆核与后继导出群二符号核。
- 对后继指向额外查看了 `DyadicPfister` 的 `localWeilIndex_pfister_sq`、`rankOneWeilSquare_mul`，`DyadicMetaplectic` 的核二符号约束及正秩非平凡核元声明，和 `DyadicTopology` 中 `Mp`、`omegaPsi`、`metaplecticK`、`tauL` 的别名。新说明正确指向现有构造，没有把尚待构造的对象写为假设。此处是指向与声明范围复核，不升级为对这些后继文件所有证明的完整审查。
- COVERAGE 第二／三章新增的覆盖边界不影响本报告主审结论；这些章节的全面核查仍在本 reviewer 范围以外。

该次中间复核没有新增确认问题；当时机械验收仍未完成。该历史等待事项现已由下列交付复核关闭，没有把进行中的构建算作通过。

## 最终交付与机械证据复核

完整交付验收位于归档目录的
`trusted-delivery/runs/20261107-063052-d5188183/`，`result.json` 为 `VERIFIED`。
已直接读取四份阶段日志及冻结 `baseline.json`，没有仅采信项目中的摘要。
另已核对项目 `docs/tasks/global-review/VERIFICATION.json` 中的根路径、完整运行引用、
结果 SHA、事件列表和源码清单与实际文件完全一致。候选版完整运行
`baseline-03/runs/20261107-062747-71819234/result.json` 也为 `VERIFIED`，与其引用哈希一致。

| 验证项 | 独立复核结果 |
|---|---|
| 冻结契约 | 交付 baseline 的 231 个文件契约全部与当前磁盘 SHA 一致；原始冻结版源码清单与归档 `original` 也全部匹配。 |
| checker／Inspect／Audit | 交付快照的三个可信程序 SHA 与 baseline 记录一致，并与原始 `baseline-01` 的程序字节一致。当前 `Audit.lean`、`lean-toolchain`、`lakefile.toml`、`lake-manifest.json`、`scripts/harness.py`、`harness/Inspect.lean` 均与原始版一致。 |
| 静态导入 | 从 `00-inspect-imports.log` 独立重建项目导入图，根入口可达全部 16 个项目模块，缺失集合为空。 |
| 构建 | `01-build.log` 为 `Build completed successfully (3820 jobs)`；运行事件退出码 0、未超时。交付构建使用此前已验证的缓存，并显示 `Replayed`；不称为另一次无缓存重编译。 |
| 最终环境 | 直接解析 `02-inspect-environment.log`，1437 个目标全部存在；所属模块、声明种类和完整序列化类型逐项与交付 baseline 一致，16 个源码模块全部导入。 |
| 原始／最终类型 | 从原始 1449 项目标与最终 1437 项目标独立重算比较：1399 项序列化类型完全相同，38 项仅绑定变量名不同，其他类型差异 0；39 项移入 `LevelFour`。移除集合恰为先前人工审查的 12 项旧接口。与归档 `evidence/type-comparison.json` 完全一致。 |
| 保留源码 | 读取比较程序后，以实际交付与归档原始文件重新计算 16 份源码的规范化 token 比较，结果与 `evidence/code-token-comparison.json` 一致；无替换或新增数学命令，删除仅在格模型与 Fourier 的已审位置。该比较去除注释、导入和选项行，不能单独充当 Lean 语义等价证明。 |
| 公理 | `03-audit.log` 明确审计 2631 个项目声明，包括私有与生成声明，只允许 `propext`、`Classical.choice`、`Quot.sound`；事件退出码 0、未超时。已阅读原 Audit 的按所属模块遍历及传递公理收集逻辑。 |
| 警告 | 最终有 13 条警告，均为已有未使用 section 参数或 tactic 风格信息。独立将原始／最终 warning 的消息按位置归一化后比较，全部相同；未通过禁用 linter 或改变定理类型清除警告。 |

上述类型复算保留 universe、常量、绑定类型、绑定方式、应用及投影等结构，
仅忽略 `forall`／`lam`／`let` 的绑定变量显示名；没有把一般“类型相似”判为相同。
检查器当前 `check` 流程会依次检查契约、静态覆盖、构建、最终环境和 Audit，
并在结束时检查候选文件未在验收期间变化。其 `VERIFIED` 状态不是单阶段通过状态。
本 reviewer 没有重新启动一次完整 Lean 构建；机械证据复核包括直接读取实际日志、
验证快照及文件哈希，并独立复算目标类型、导入图和源码比较。

长期证据的版本标识如下，路径均相对归档目录：

| 证据文件 | SHA-256 |
|---|---|
| `trusted-delivery/baseline.json` | `fc4b8ca40ba687a01a972e933a763dc1a0820f45ed9d32aa8271a22f0f707a4a` |
| `trusted-delivery/runs/20261107-063052-d5188183/result.json` | `45173942650e0f85572e2c0c71c680514585efd592d094a58d6d4c6fbad6dcb2` |
| `evidence/type-comparison.json` | `f103beb67e8631172f1cdde8bf366fe8ff84637e2b47a8b4c00b937b1015fde5` |
| `evidence/code-token-comparison.json` | `753f74ec140e980c8bb4a0085ac613a09ce2b256eb0481c2116f5a4ba174a7dc` |
| `evidence/final-build-warnings.json` | `2ad5264a32c23a99de82c0345004d290067308c56aab07ca2f2d6b4a8a82ebea` |

所核对项目 `docs/tasks/global-review/VERIFICATION.json` 的 SHA-256 为
`1aaadadc8fda80d673ccff190d1bf111e3843ebe4f5c972016da2e86ebd0a20a`。

## 发现分级

- 确认错误：首次审查与最终复核均无；本 reviewer 没有待修复的历史确认发现。
- 未验证疑虑：未形成具体数学反例或有证据支持的语义疑虑。以下验证限制不计作缺陷。
- 可选改善：无必须提出的精简或文字改动；未为凑齐发现而新增建议。

## 验证限制与当前未验证事项

- 本 reviewer 没有可用 Lean LSP 工具，初审没有使用构建期间的陈旧 `.olean`；最终机械验证采用已完成的可信快照日志与独立数据复算，未另行无缓存重建 Lean／mathlib。
- 源码检索未见主审六模块的 `sorry`、自定义公理或 `native_decide`；传递公理依赖另由上述原 `Audit.lean` 执行记录支持。审计仅针对已经导入和编译的声明，不能证明未形式化的论文内容。
- 未独立重证 mathlib 底层定理；未完整审查后续 metaplectic、Gaussian、拓扑覆盖和第二／三章证明。对这些文件的补充读取仅为确认旧接口替代链中的对象、假设和公式。
- 没有追查论文引用文献的全部原始规范约定，也未把尚缺的一般未归一化 Weil 指数阶数定理算作已证明。当前文档对这一界限有明确说明。
- 本报告的原文语义结论限于列明的主审与补充范围。类型、token、构建及公理检查没有扩大人工审查范围，也不能替代原文语义核对。实际交付的当前待审机械事项已关闭。

## 交付汇总文档复核

2026-11-07 核对实际交付的 `docs/tasks/global-review/REVIEW.md`，SHA-256 为
`0e5dc269affbe7091f08156be6a640819bce933148144f208b4c7a6a5f1c4418`。
其关于本报告的审查范围、无未解决确认问题、1437 项目标类型比较、2631 项声明公理审计、
13 条既有警告以及缓存复用和人工审查界限的表述，与已独立核实的证据相符。
另直接计数确认数学模块由 17 个减为 15 个、源码由 20329 行减为 20137 行；
确认当前 `.harness/active.json` 指向长期归档的 `trusted-delivery`，项目 skill 与原始版相同。
未发现需要纠正的汇总准确性或范围表述问题。

逐一解析并确认汇总中的三个相对报告链接实际指向已交付的
`review-foundations.md`、`review-weil.md`、`review-chapters23.md`，
`VERIFICATION.json`、`COVERAGE.md` 和 `STATUS.md` 链接也均存在于同一交付目录。
追加本记录之前，交付的基础报告与本 reviewer 的最终报告逐字节相同。
本次仅复核汇总的准确性与链接，没有重新构建，也没有扩大既有数学审查范围。
