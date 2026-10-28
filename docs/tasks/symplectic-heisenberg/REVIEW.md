# §1.3 完整辛作用与 Heisenberg 协变：独立审查报告

审查日期：2026-10-21。审查版本：`symplectic-heisenberg` v2，含中心表述修订及两条中心定理。

**结论：本轮范围内通过独立实质审查及机械验证。** 初审发现一项 P2 文档范围错误；作者修复后，已复核对应证明、文档与完整环境。最终版本没有未解决的确认问题，也没有需要继续追查的未验证实质疑虑。本结论不覆盖完整 metaplectic 二重覆盖、任意辛元素的交织算子、完整 Weil 表示或 `τ_L`。

## 版本与独立性

交付由同目录 `DELIVERY.sha256.json` 标识；逐项核对全部 267 项文件，均匹配。清单排除自身和本报告，避免自引用散列。

| 对象 | SHA-256 |
|---|---|
| `DELIVERY.sha256.json` | `2c8b1debbc079117aeab36a29be4c1606e6632135273bdad726f712246862769` |
| `Char2Theta/Section1/DyadicWeil.lean` | `47570601ee644365773ed921443127ad8047edd5773a0c14303a99868f791fbc` |
| `README.md` | `5473746acdf0734c0cf3f238b83e9fe8ac28cca61546ad0208bcc0e984949e93` |
| 本任务 `PLAN.md` | `e68521c341349674e9e6a7dad0cee814e39169ba555a15c2d08b37502eb4eaaa` |
| `harness/tasks/symplectic-heisenberg.json` | `95f818bd5bfd9284bb4ff14dea2f3c45ad9fbac5a590507eb9cf2d3eb11950f6` |
| `IndependentChecks.lean` | `28605d2c9541930898dfb66e86a6b0d866f162996de0dfac1c0665aee31ae630` |
| 原文 `docs/Char2Theta.pdf` | `72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc` |

审查者由隔离上下文启动，未参与起草，未读取原聊天、聊天摘要、作者自评、作者过程日志或既往审查报告；未递归委派，未修改候选数学源码。接收材料仅为客观要求、原始／候选文件与必要参考。作者提供的运行状态没有作为本报告的通过依据。

逐行检查本轮新增定义、陈述和证明，联系原有 `W`、`pairing`、`K`、基与矩阵作用、双线性中心扩张、Heisenberg 群、Schrödinger 表示、三类算子和 L² 延拓的完整相关上下文；对照原始与候选 README、任务陈述、任务清单及冻结 harness。原文 PDF 第 3–4 页经过文字提取与图像核对。另自行编写并运行语义检查。

## 按严重性列出的发现

### P2：任意交换环上的“固定中心”超出实际结论——已修复并复核

**初审位置：** v1 `README.md:110`、`DyadicWeil.lean:2010` 的新增说明，以及本任务 `PLAN.md:21` 的对应无条件表述。

**证据：** `heisenbergSymplecticAction_center` 实际证明逐点固定指定中心坐标子群 `{(0,t)}`；任意环上它未必等于整个群中心。对 `ZMod 2`，cocycle `pairing` 对称，整个 `LocalHeisenberg (ZMod 2) 1` 是交换群，Weyl 却把 `((1,0),0)` 送到 `((0,1),0)`。对 `ZMod 4`，`((2,0),0)` 也属于中心而不被 Weyl 固定。独立检查中的 `every_element_central_mod_two`、`centralCounterexample2_not_fixed`、`centralCounterexample4_central`、`centralCounterexample4_not_fixed` 均经 Lean 检查。

**影响：** 正确的中心扩张结论被文档扩大为错误的一般群中心结论；这不是现有 Lean 定理的内核正确性错误。

**建议及实际修复：** 任意环情形明确写为固定中心坐标子群，另在足够条件下识别整个中心。最终 `README.md:110,166`、`PLAN.md:21,29–33` 和 `DyadicWeil.lean:2010` 已作准确区分。新增 `localHeisenberg_mem_center_iff`（第 2047 行）在 `[NoZeroDivisors O] [NeZero (2 : O)]` 下证明中心恰为零标签；`heisenbergSymplecticAction_fix_center`（第 2080 行）据此证明整个中心逐点固定。中心性先推出 `2 * pairing = 0`，再消去非零的 2，最后利用坐标配对非退化得到零标签，推导完整。独立实例验证这些条件自动适用于 `ℚ₂` 的代数域，无须另加有限维或拓扑条件；秩零也成立。原文局部域目标因此没有新增实质假设。

修复返回形式化阶段建立 `trusted-v2`，旧 v1 保留；复核依据 v2 的新契约及最终交付文件。**该问题已关闭。**

未发现其他确认错误。没有为凑数提出可选改进；当前新增内容的记号、层级、详略及中英文说明方式与相关上下文一致，没有影响理解的重复。

## 数学与覆盖核对

| 核对项 | 结论与依据 |
|---|---|
| 原配对与群乘法 | 保留 `x·y′−x′·y` 和中心项 `t+t′+pairing`，不引入 `1/2`。第 2011 行的动作严格是 `(v,t)↦(gv,t)`，乘法保持来自保配对，逆来自原辛群的群逆。 |
| 完整原群与忠实性 | `K` 仍是 mathlib 辛矩阵群。第 2090 行通过全部标签上的线性作用还原矩阵；对任意交换环和 `n=0` 都成立。没有用另一个抽象群替代原群。 |
| 实际辛矩阵 | 第 2102 行的 `symplecticOfLinear` 用原基下矩阵和既有保配对充要条件构造群元素。三类元素的作用分别为 `(y,−x)`、`(eᵀx,e⁻¹y)`、`(x+B_Qy,y)`，并与已有 Heisenberg 自同构相同。 |
| Fourier 符号 | 正号核 `ψ(2x·y)` 和原 Schrödinger 平移 `z−y` 对应 `(x,y)↦(y,−x)`。独立整数实例检验了正负号。 |
| 非交换换元次序 | 第 2229 行中 `e.trans a` 是 `a∘e`，右侧为 `g_e g_a`，与已有 `D_eD_a=D_(a∘e)` 一致。独立二维剪切与换位例证明相反乘积确实不同，避免交换特例掩盖顺序错误。 |
| 任意二次型与剪切加法 | `B_Q` 来自 mathlib `Q.associated`，即半极化形式，系数和正号与 Schrödinger 公式一致。第 2185、2245、2283 行没有非退化假设。零型及二维非零退化型 `Q(z)=z₀²` 的独立检查分别得到恒等作用及 `B_Qy=(y₀,0)`。 |
| 联合连续性 | 第 2135 行直接证明乘积空间 `K F n × LocalHeisenberg F n` 上的动作连续，使用矩阵子空间拓扑及原 Heisenberg 坐标拓扑。假设仅为赋范域，不是只证明每个固定群元的作用连续。 |
| 完整 L² 协变 | 第 2264、2273、2283 行均量化任意 `u : LocalL2 F n`。通过群作用识别调用已有全 L² 协变；追踪原证明确认其从稠密测试函数空间连续延拓而来。保留有限 dyadic 扩张、Borel 结构和原导子条件，无额外非退化性条件。 |
| 既有内容与完成边界 | 其余六个主题模块未改；原 `DyadicWeil` 数学声明及证明保留，仅补充导读和新节。七模块结构保持。README 明确未构造任意辛元素交织子、metaplectic 二重覆盖、完整 Weil 表示或 `τ_L`，与实际成果一致。 |

## 独立机械验证与复现证据

独立建立 `/private/tmp/char2theta-review-symplectic-action-20261021/project-v2`，不复制任何项目 `.lake/build`，重新编译七个主题模块和入口；仅复用锁定的外部依赖缓存。所有依赖 Git HEAD 与 `lake-manifest.json` 的提交一致。本审查未挂载 Lean LSP 工具，采用源码检查与 `lake env lean` 的命令行验证。

冻结检查器复制到独立 `trusted-v2`；只重绑定副本 `baseline.root` 至独立路径。源 baseline 未改；逐项确认仅该字段不同，checker、Inspect、Audit 及其冻结哈希保持不变。直接执行复制的完整 checker，未依赖候选 wrapper 或作者成功标记。

| 检查 | 最终结果 |
|---|---|
| 原声明／定义／上下文及保护文件契约 | 通过 |
| 静态导入覆盖 | 通过：8 个入口／主题模块（七模块加总入口；Audit 另计） |
| 独立项目构建 | 通过 |
| 最终环境及冻结目标类型 | 通过：24 项目标 |
| 原有公理审计 | 通过：1,395 项项目声明（含私有和生成声明），仅 `propext`、`Classical.choice`、`Quot.sound` |
| 独立语义检查 | 退出码 0，无错误或警告；边界实例、反例、复合顺序和退化二次型检查通过 |
| 最终文件一致性 | 候选全部冻结契约输入与独立验证副本一致；交付清单 267 项全部匹配 |

证据文件为同目录 `IndependentChecks.lean`、`independent-semantics.log`、`independent-full-check.log`、`independent-build.log`、`independent-setup.json`。从项目根目录可用下列命令复现语义检查：

```sh
lake env lean docs/tasks/symplectic-heisenberg/IndependentChecks.lean
```

完整独立运行记录是 `trusted-v2/runs/20261021-131110-b547db6e/result.json`，状态 `VERIFIED`；准确的独立根目录、命令和基线重绑定信息载于 `independent-setup.json`。空构建目录的 v1 首次检查曾因解析器需要项目 olean 而失败；先独立构建后完整重跑通过。v2 同样先从空项目构建目录重建再执行完整检查，没有把失败或单阶段结果计为验收通过。

另核对安装用 `delivery-state-v2`：其 baseline 与候选 `trusted-v2` 仅 `root` 不同，分别为 `/Users/zheli/科研/AI4MATH/Char2Theta` 与候选目录；checker、Inspect、Audit 及冻结 `source/` 内容完全相同。候选 baseline SHA-256 为 `053db137c80aaf1d9169423b1fa3e9885623250a870ac69837ede2f604e87488`，安装重绑定后为 `d8a114be04430bbdbb2e9615d43f4247079f140e8a7eea2d57ca70145f39273c`。本报告确认该重绑定，不把尚未在安装目录执行的运行说成已经完成。

## 验证边界

没有从零重编 Mathlib 或 Lean 工具链；冻结检查器也不构成对恶意元程序或同账号篡改的隔离沙箱。独立语义实例用于检查符号、边界情形及覆盖陈述，不替代已通过 Lean 内核的一般证明。新增内容逐行审查并追踪了必要的既有接口；没有重新审查全部既有 Gaussian 推导或整篇论文。交付源码未使用 `sorry`、`admit`、自定义公理或 `native_decide`。本轮所有确认问题均已修复并复核，未完成数学范围仍按 README 明示保留。
