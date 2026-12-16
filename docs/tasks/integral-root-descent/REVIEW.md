# 第二章积分根参数下降：最终交付版独立审查报告

审查日期：2026-11-05。适用项目：`/Users/zheli/科研/AI4MATH/Char2Theta`。

**总体结论：本次交付增量通过独立语义审查和修复复核，未发现尚未解决的确认错误。** 实际 `Char2Theta/Section2/CanonicalRoots.lean` 与已独立编译通过的 `proofs-v2c.lean` 逐字一致，SHA-256 为 `31f9b07b5af9c2d14171855a1faaeb66c43215eede8a301a345be512426a37cf`。候选版与实际交付目录的完整冻结验收原始结果均为 `VERIFIED`；原公理审计通过。此结论限于下述已形式化范围，不表示第二章已全部完成。

## 适用版本与范围

以下为实际交付文件的 SHA-256。已逐项核对实际字节、冻结交付契约及包装核验记录；`VERIFICATION.json` 的哈希由审查者另行计算。

| 文件（相对项目根目录） | SHA-256 |
|---|---|
| `Char2Theta/Section2/CanonicalRoots.lean` | `31f9b07b5af9c2d14171855a1faaeb66c43215eede8a301a345be512426a37cf` |
| `README.md` | `dc9e8b0778e336f83e6d87b44b84e0abc51f282d1d89f13b4bf4e3919ca66b48` |
| `harness/tasks.json` | `98155c1fcdaafbf08acd8581aa2e48896ed01ce2d44cacce79c373cc1a6cb3d9` |
| `harness/tasks/integral-root-descent.json` | `8348190965d68f964bccc65375216a60c24ea38412922122ddf90094cc273bae` |
| `docs/tasks/integral-root-descent/PLAN.md` | `26be5f8545b71b41690568d9ae9053e178051e12a677310033c32ede5d9f21fa` |
| `docs/tasks/integral-root-descent/STATUS.md` | `8b948875d4ae5ad297b0e35d8638dd11a0ddb6e490e443c440babe26a948490b` |
| `docs/tasks/integral-root-descent/VERIFICATION.json` | `edb6f41e7cbdadf8cbcdd8bbcbdae127c91c21868ccc34818da59a3d337a6ae9` |

原版保存在证据目录 `original/`，与首次提供的原版核对一致。原 `CanonicalRoots.lean` SHA-256 为 `daabe7678db3ffff643d3a542c2b3998ff71b80491d93ce587cc449a0d0e03ca`。实质审查包括最终文件第 600–1305 行的全部新增内容及模块范围说明、36 项验收目标、配套文档；同时检查原有根提升和第一章相关对象定义。原论文 `docs/Char2Theta.pdf` 第 4–5 页已按完整页面图像核对，PDF SHA-256 为 `72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc`。

下文“证据根目录”指 `/Users/zheli/科研/AI4MATH/review/char2theta_integral_roots_20261105`。除明确标为历史版本外，源码行号均指上述实际交付文件。

审查者未参与写作，未读取主对话、其摘要或作者自评，未递归委派。任务文档作为交付物检查，其自述没有代替源码或原始验收证据。整个审查仅修改本报告，源码保持只读。

## 实质审查结论

1. **原对象及数学条件保留。** `Mp`、`metaplecticK`、`tauL` 仍是第一章的原实际导出群、整数辛群原像及实际格表示。积分根同态由原根提升经整数环嵌入及 `codRestrict` 得到；没有替换为抽象覆盖或条件性表示。有限 dyadic 扩张、导子、可测/Borel 条件沿用原上下文，实际结论未增加分裂性、生成性或周期性假设。通用下降引理需要的输入均由实际根族的定理提供。

2. **参数下降只发生在作用中。** `rootParameter_congr` 与 `rootRepresentationMod`（610–637 行）使用主理想商的相等判据和 mathlib 的 `QuotientAddGroup.lift`。长根相位差为 `4u xᵢ²`，和根相位差为 `4u xᵢxⱼ`，差根坐标差为 `2u xᵢ eⱼ`，所以相应周期性正确。这里使用有理整数生成的 `(4)`、`(2)`，没有混同于一致化元的一次理想或限制为非分歧扩张。结论是原 `τ_L` 中的算子相等，不是原 metaplectic 根元素相等。

3. **负根方向与 Fourier/Weil 标量正确。** 实际积分 Weyl 元仍保留原 Gaussian `localWeilIndex` 标量（887 行起）。负根仍为 `w⁻¹ x(-t) w`；912–919 行的负根元素接口直接取原同态的值，922 行起的连接定理仍指向原 `canonicalNegativeQuadraticRoot`。结合原固定基矩阵定理，它们具有正的左下块参数。960、988 行起的有限作用是 `D⁻¹ M₋ₜ D`，保留负相位；仅共轭中的中心标量被消去，没有将实际 Weyl 元改定义为无标量 Fourier 算子。差根相反方向由交换指标得到，与原固定基矩阵一致。

4. **有限商表示与原实际作用精确连接。** 五个 `*RootRepresentationMod` 仍由 `tauL.comp integralCanonical*RootHom` 下降到有限参数群。正负长根使用 `A=𝒪/4𝒪`，正负和根及差根使用 `R=𝒪/2𝒪`；商的有限性已有第一章实例。五个 `_mk` 定理逐代表元连接原实际作用。格空间仍为原 `LocalLatticeSpace`，没有更换表示空间或把条件性抽象接口当作已构造表示。

5. **式 (2.4) 的根词和覆盖范围准确。** 642–648 行保留 `wα(a)=xα(a)x₋α(-a⁻¹)xα(a)` 与 `hα(a)=wα(a)wα(-1)` 的顺序。通用证明从加法参数律得到 `wα(-1)=wα(1)⁻¹`，并显式证明逆元的同余。1211、1246、1278 行起的定理覆盖正负长根、正负和根及两个方向的差根。整数环单位的模四类为一，正确表达这些根词的深单位条件。结论为 `τ_L(hα(a))=1`；未声称 `hα(a)=1`、命题 2.2 或整个深同余子群分裂。

6. **接口修订保留原命题。** `tauLOperator`（693–694 行）直接定义为原 `tauL` 的 `Module.End`，697–699 行以 `rfl` 连接原作用。原 35 项目标中 12 项陈述文本不变，23 项仅改用定义相等的算子或积分元素接口；显式量词、假设和结论保留。新增第 36 项为 `tauLOperator_apply`。从 v2 到交付版只修改 12 个目标的证明体，36 个声明头逐字不变，全部定义和全局选项未变。显式 `hv`、`change`、`hp`、`hn` 用于限定 elaboration 和改写的形态，不引入新数学输入。

7. **文档范围、记号和可读性。** README、PLAN、STATUS、任务清单与实际证明一致，明确区分参数商表示与完整覆盖群的商。积分根生成性、命题 2.1 不可约性、命题 2.2、完整深同余分裂、式 (2.6) 和命题 2.3 没有被报告为已完成。原记号、类型及算子约定保留。相似根族的证明虽有重复，但各自提供明确接口；修复增加的类型说明有确定 elaboration 路径的作用，没有发现应删除而不损失信息的实质冗余。

## 机器核验及原始证据

| 检查 | 独立核对结果 |
|---|---|
| 审查者的文件级核验 | 固定 Lean 4.32.0 编译完整 v2c 源码，并追加 23 个旧陈述类型的 `example`，直接用对应新定理作证明；退出码 0。实际交付源码与该版本逐字一致。 |
| 35 项定义相等检查 | `ContractEquivalence.lean` 的 35 个 `Iff.rfl` 逐项匹配原、新命题正文及全部原绑定条件。`ContractEquivalenceFull.lean` 的前缀与实际交付源码逐字一致，后缀与可重用检查文件去掉 import 后一致；原始日志无错误，退出码文件为 0。 |
| 候选版完整冻结验收 | `baseline-v2/runs/20261105-012449-b0e795bf/result.json` 为 `VERIFIED`；检查陈述/定义契约、导入覆盖、构建、最终环境和原公理审计，各执行阶段退出码为 0。构建日志记录 3733 jobs 成功。 |
| 实际路径完整冻结验收 | `trusted-delivery/runs/20261105-014330-20a63040/result.json` 为 `VERIFIED`，root 正是实际交付项目；构建成功，所有执行阶段退出码为 0，无超时、无 error。已读冻结 checker，确认 `VERIFIED` 对应完整 `all` 检查而非单阶段。 |
| 目标与模块覆盖 | 候选冻结目标、交付冻结目标和交付最终环境中，36 项目标的名称、种类、所属模块及 elaborated type 均逐项完全相同；最终环境包含全部 12 个项目模块。此比较由审查者重新计算，并非仅采信 `target-comparison.json`。 |
| 原始公理审计 | 候选及交付原始日志均记录审计 2109 个项目声明（含私有及生成声明），只允许 `propext`、`Classical.choice`、`Quot.sound`。两份冻结 `Audit.lean`、实际项目 `Audit.lean` 与原版逐字相同。 |
| 版本绑定与可信程序 | 实际文件哈希与交付冻结契约及 `VERIFICATION.json` 清单全部一致；包装记录中的运行阶段和结果哈希与原始 result 相符。两份基线的 `checker.py`、`Inspect.lean`、`Audit.lean` 逐字一致，工具链和依赖锁未变。 |

Lean 固定为 `leanprover/lean4:v4.32.0`；mathlib 锁定提交与所读安装目录 HEAD 均为 `81a5d257c8e410db227a6665ed08f64fea08e997`。交付源码静态检索未发现 `sorry`、`admit`、自定义 `axiom` 或 `native_decide`；最终判断同时依据传递公理审计，没有以静态扫描替代审计。

关键证据的 SHA-256：

| 证据根目录下的文件 | SHA-256 |
|---|---|
| `trusted-delivery/baseline.json` | `1f0b0ec26c9ead09a0dbe5b6d73cb0904bd937bebd8f346828ae3c70224e8681` |
| `trusted-delivery/runs/20261105-014330-20a63040/result.json` | `d3652ffc8ddfe06aa7e9024b8eef7c1ae8f69bbb741bafa248b4749457ef7bdf` |
| `trusted-delivery/runs/20261105-014330-20a63040/03-audit.log` | `47dfda218c26f74868b1a777dc7421eacb34f1c5fb8d09da3be42ad95945df60` |
| `baseline-v2/runs/20261105-012449-b0e795bf/result.json` | `bc6223bd6e00165aed706f25023a44495adc2ffe41bf08a4054262642eab0dc1` |
| `ContractEquivalence.lean` | `ddd6f279fbb4aa79831910cf3e0bb59b8b6dd1e2aa5f02d4537caa7b00ac9bc4` |
| `ContractEquivalenceFull.lean` | `b289f614a8786837f9f89bed1da19039de6b543d548fea4444d20673daf26a9c` |
| `contract-equivalence.log` | `9d1f8997ee654d5d20fa1591fb79b46d27500eae188d1a3c03ff9855cbbf2ccd` |
| `target-comparison.json` | `8b48ca65f5b5708f43ea0f82e65abde1baeaa22bb8dabde30b56bbd3eb9ab351` |

## 当前发现（按严重性）

### 确认错误

没有尚未解决的高、中或低严重性确认错误。下节的中间版本编译问题已在当前确切哈希上复核关闭，不是当前交付缺陷。

### 未验证疑虑

未发现尚需核实的具体数学疑虑。完整项目检查由冻结执行器运行，审查者核对原始结果、日志、程序一致性及文件绑定，并独立运行了当前完整文件与旧类型检查；没有另行从零重建全部 mathlib 依赖。审查也未重新逐条证明第一章所有既有结果。未完成的第二章后续目标属于明确范围限制，不是本次已承诺增量的遗漏。

### 可选改善（低优先级，非阻断）

`CanonicalRoots.lean:702,719,736,843`：编译器提示前三个纯格周期性引理未使用可测/Borel 实例，模四推出模二引理未使用有限维实例。影响仅是接口携带可省略的既有上下文，不构成新全局假设或证明漏洞。日后允许调整这些声明时可用 `omit` 收紧接口；本次无需因此改变冻结陈述。

## 历史失败及修复复核

历史记录保留必要失败事实，与当前结论分开：

- **v1 初始化不完整。** `baseline-v1/runs/20261105-002554-d16b078d/result.json` 记录 build 在 1800 秒后超时、退出码 -9，状态为 `BASELINE_INCOMPLETE`，不是验收通过。系统采样落在 `writeModule → symbolFrequencyExt → localSymbolFrequencyMap` 路径；逐声明计时支持元数据展开耗时的诊断，但单次采样不能证明全部超时时间均花在该处。最终 PLAN 已准确区分这两类证据。新形式化版本另建基线，未覆盖此失败记录。
- **v2 中间证明体适配失败。** `proofs-v2.lean` SHA-256 为 `3251c37f04f11fe46f582aa8060db5d15da86a1d95dacfe3e3279eec0a92673d`。审查者完整检查的退出码为 1：当时 969、994 行负根作用出现心跳超时，1015、1033 行负根同余目标未闭合，1051、1075、1099、1123、1147 行五个参数理想证明没有将封装后的零参数作用化为 1，1175、1212 行附近环面词证明超时。这些是当时已确认的编译阻断，不是数学反例；当时没有将该版本报告为通过。

| 已关闭问题 | 当前修复位置与依据 | 状态 |
|---|---|---|
| 负根作用改写超时 | 960、988 行起，显式类型的 `hv` 接通原同态取值与负二次根，保留负相位和共轭顺序。 | 已关闭 |
| 负根同余中 `he` 不能改写 | 1017、1039 行起，先 `change ... at he` 为原 `tauL` 表达式，再使用乘法性。 | 已关闭 |
| 五个参数理想目标不匹配 | 1061、1091、1121、1151、1181 行起，对目标和 `he` 显式转换后，用原 `ofAdd_zero`、`map_one`。 | 已关闭 |
| 深单位环面词的展开超时 | 1211、1246、1278 行起，显式对齐目标及 `hp`、`hn` 类型后应用原通用定理。 | 已关闭 |

这些修复仅改 12 个证明体。当前完整文件和 23 项独立旧类型测试退出码为 0，随后候选及实际路径完整冻结验收均通过，故全部历史确认问题已关闭。初审指出的两处英文连写也已改为空格；未通过降低心跳检查、削弱陈述、增添假设或引入公理规避问题。
