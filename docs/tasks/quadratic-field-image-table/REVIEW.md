# quadratic-field-image-table 独立审查

**PASS。** 2026-12-12，Lean 4.32.0。三个定义、九个定理与专著第 23 页 §7.2 及冻结计划一致。按严重性统计，阻断、高、中、低级问题均为 0。最终源码 SHA-256 为 `44b28172e007ddd0678cdd5c60873d7fb4e0d748b9d6c37deb85a767eaf1905a`。

## 数学与实例

直接读取第 23 页的正文和表头。原文固定秩一，在分歧域取 (ϖ²=2) 和特征 (ψ(a+bϖ)=χ(b))。实现采用具体域 `QuadraticAlgebra ℚ_[2] 2 0`、第二坐标特征 `psi χ` 及已证的 `psi_conductor`。导子四的特征由 `exists_smooth_character_conductor_four` 保证存在。这些群阶及同余像结论对任意这样的特征成立，涵盖原文取 `χ(1)=i` 的情形。非分歧一行对任意 `e=1, f=2` 的域成立，次数公式给出 `[E:ℚ₂]=2`。[专著第 23 页](../../Char2Theta_monograph_68p.pdf#page=23) · [冻结计划](PLAN.md) · [实现](../../../Char2Theta/Section4/QuadraticFieldImageTable.lean)

| 声明 | 核对结果 |
|---|---|
| `epsilon`、`epsilon_layer` | 定义取整数代表元 `varpiInt` 的模二剩余类。均匀化元和理想层的阶给出 `J=εR`、`\|J\|=2`，模二坐标将 ε 送到对偶数的 (0,1)，故 ε 非零，J 恰为 {0,ε}。 |
| `levelTwo_generators` | 左侧是模二约化核在原格表示下的实际像。证明从 `pauliJ` 的正规形推出标量为 ±1、两个标签各为 0 或 ε，并验证三个生成元均在像中。标量是负恒等，X 用第二个 Heisenberg 分量作平移，Z 用第一个分量作调制。 |
| `generator_relations`、`generatorWord`、`levelTwo_coordinates` | 三对生成元交换且平方为一。字按标量、平移、调制顺序取三位指数。三个单位向量分别映到 −I、Xε、Zε，故同态满射到整个同余像。源与目标的阶分别算得 8，遂得乘法同构及对每个三位向量成立的逆坐标公式。该公式同时保证三个生成元独立。 |
| `imageRow`、`rankOne_row_formula` | 四列直接取复格空间的维数、`metaplecticK ⧸ levelFourSharp` 的阶、`tauL` 的实际算子像的阶及该像中心的阶。推论 3.4 与秩一辛群阶给出中间两列。中心定理把中心识别为标量根的像，标量作用的单射性保证第四列等于单位根数。 |
| `q2_row`、`unramified_row`、`ramified_row` | 各自将底域参数代入通式。独立代入结果见下表。 |
| `quadratic_nonisomorphisms` | 逐一投影第二、三、四列。每一对群的乘法同构都会诱导等基数，分别与 7680 ≠ 6144、3840 ≠ 384、4 ≠ 2 矛盾。三项 `IsEmpty` 对应原文末句的覆盖群、算子像、标量中心。 |

令 `s=q(q²−1)`，`m` 为同余标量阶。独立代入的四列为 `q^e`、`2 q^((2e−1)3) s`、`m q^(2⌊(e+1)/2⌋+3(e−1)) s`、`m`。

| 域 | (e,q,m) | 格维数 | 模四覆盖阶 | 实际 Weil 像阶 | 像中心阶 |
|---|---|---:|---:|---:|---:|
| ℚ₂ | (1,2,4) | 2 | 96 | 96 | 4 |
| 非分歧二次域 | (1,4,4) | 4 | 7680 | 3840 | 4 |
| ℚ₂(√2) | (2,2,2) | 4 | 6144 | 384 | 2 |

对目标文件执行 `lake env lean -DwarningAsError=true Char2Theta/Section4/QuadraticFieldImageTable.lean`，退出 0，无诊断。扫描 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`，命中 0。在标准输入中执行 `lake env lean -DwarningAsError=true --stdin`，从 `import Char2Theta` 的实际环境读取本模块的 `Meta.instanceExtension.ext.getModuleEntries`，结果为 0，涵盖全局与 scoped 注册。分歧域的赋范域、赋范代数、有限维及秩一坐标空间的 Borel 实例均成功合成，退出 0。此模块未引入实例冲突。

## 契约与冻结文件

- [任务清单](../../../harness/tasks/quadratic-field-image-table.json)与冻结清单内容一致，只开放该模块九个指定证明体。[总入口](../../../Char2Theta.lean)直接导入交付模块。逐项比对计划中的三个定义体和九个定理头，均一致。利用最终解析日志中的证明范围独立重算，屏蔽九个证明体后的源码 SHA-256 为 `9adf544029e5fbca6c267c4d27e90596175b9e46ebb938697e7bfc2c4046d731`，与冻结值一致。
- [现行 SourceContracts](../../../harness/SourceContracts.lean) 的前 **45,730 字节**与[第 4 轮 v2 快照](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/source/harness/SourceContracts.lean)逐字节相同，完整保留 110 个 `example`。追加 3,545 字节，含本轮 10 个 `example`，合计 120 个。新增契约直接展开四列对象、三对非同构和三位逆坐标，并单独核对三个标准向量的顺序。
- 本轮初始快照 **288/288** 个文件匹配清单。当前项目 **287/287** 个不可编辑文件匹配冻结 SHA-256，其中包含任务显式保护的 **67/67** 项。外部运行器信任文件 **5/5** 匹配。另以第 4 轮 v2 副本对照，`lean-toolchain`、`lakefile.toml`、`lake-manifest.json`、`Audit.lean` 和两份 PDF 均逐字节相同。
- 对前序相关的六份现存冻结清单逐项验算，其源文件及信任文件均匹配各自哈希，包括第 4 轮 v2 的 285 个源文件及 5 个信任文件。检查其余历史记录时，49 个既有 `review/char2theta_*` 目录中的文件修改时间均早于本轮冻结。本次审查只读取历史快照。

## 检查点与最终运行

按时间读取各次 `progress.json`。成功的进度运行从 **0/9 至 9/9** 逐一递增，每次的 `completed` 都是清单中相应长度的有序前缀，`next` 指向下一目标。冻结建档另有一次 0/9。历史运行 `20261212-165643-9bd47b8f` 在 `epsilon_layer` 的模二坐标等式处因类型不匹配被拒，记录为 `UNAVAILABLE`；随后 `20261212-165708-fe1e64cd` 已通过 1/9。最后一个进度检查点为 `20261212-170620-c334d9ed`。[运行档案](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/)

[完整运行 20261212-170641-95bc1ca4](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170641-95bc1ca4/result.json) 记录 **VERIFIED**，九个子进程均退出 0，无超时。静态导入图从总入口可达 **32/32** 个交付模块，构建完成 **3,842** 项；构建日志中旧模块的 linter 警告未涉及目标文件。最终环境含全部交付模块和九个本轮定理。核读头部回放及检查器，最终覆盖文件为 `import Char2Theta` 加冻结头部，Lean 内核逐项检验实际定理类型与冻结命题定义等价。冻结的 `SourceContracts.lean` 以警告为错误回放通过。[最终进度](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170641-95bc1ca4/progress.json) 为 **9/9**、`next = null`，与顶层进度逐字节一致。

[公理审计日志](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170641-95bc1ca4/08-audit.log)覆盖 **3,381** 项声明，包括私有声明与生成声明。九个目标的依赖均为 `propext`、`Classical.choice`、`Quot.sound`。使用 `shasum -a 256` 计算当前源码和完整运行所存源码的哈希，并核对 9/9 进度快照，三者均为报告首段所列值。初始 0/9 快照保存着待证版本，九个证明体之外的内容由冻结骨架校验。完整 harness 采用归档执行证据，本次独立执行的是单文件编译与总入口实例检查。
