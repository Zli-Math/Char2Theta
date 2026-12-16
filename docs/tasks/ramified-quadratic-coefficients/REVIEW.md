# ramified-quadratic-coefficients · v3 独立审查

**裁决：PASS。** 九个定理与专著第 23 页及 v3 冻结陈述相符。仅导入 `Char2Theta` 时，两项 ℤ₂ 标量相容性检查均以退出码 0、零诊断通过。未发现严重、中等或轻微的任务缺陷。审查日期为 2026-12-12。

交付源码 SHA-256 为 `0f0bcf0f79a68224b732376ddacca3cb3ffae9369505af4242295c85e3ed40f2`。工作区文件与最终运行保存的源码逐字节相同。[系数模块](../../../Char2Theta/Section4/RamifiedQuadraticCoefficients.lean) · [最终运行](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-013040-6a08bcfe/)

## 数学核对

专著 §7.2 第二段取 ϖ² = 2、e = 2、f = 1，基特征满足 ker ψ₀ = 4ℤ₂、ψ₀(1) = i。式 (8.1) 在此取 δ = 2ϖ、u = 1。对 x = a+bϖ、y = c+dϖ，缩放迹配对是 ad+bc，在基 (1,ϖ) 上的矩阵行分别为 (0,1) 与 (1,0)。这同时给出第二坐标泛函和自对偶整数格。[专著第 23 页](../../Char2Theta_monograph_68p.pdf#page=23) · [冻结计划](PLAN.md)

| 定理 | 源码与原文的对应 |
|---|---|
| `integral_basis` | 谱范数给出 ‖ϖ‖² = 1/2。ℚ₂ 的非零范数取 2 的整数次幂，故非零 a 与 bϖ 的范数相异。结合闭单位球刻画得到两个坐标均属 ℤ₂，并构造实际整数环的有序基 (1,ϖ)。 |
| `varpi_uniformizer` | 坐标乘法给出 ϖ² = 2。在 DVR 中把 ϖ 写成单位乘素元的 m 次幂，由 2 = ef = 2mf 得 m = 1。构造出的素元嵌入 F 后正是 ϖ。 |
| `local_parameters` | 二次代数的基给出次数 2，ϖ² = 2 给出 e = 2，继而 f = 1。 |
| `scaled_trace` | 左乘矩阵的迹为 2a；对任意域元素计算得 Tr((a+bϖ)/(2ϖ)) = b。 |
| `trace_dual_integers` | 对 y = 1、ϖ 分别检出 b、a 的整性，反向由整数环乘法封闭得到。换元得到普通迹的对偶格 (2ϖ)⁻¹𝒪。 |
| `mod_two_coordinates` | 在每个整数代表元上逐坐标约化至 𝔽₂[ε]/(ε²)，ϖ 映到 ε。映射满射，有限两端同基数，故为环同构。 |
| `mod_four_coordinates` | 模四乘法保留 2bd，目标环仍满足 ϖ² = 2。证明逐代表元确定环同构，并给出 16 个元素。 |
| `psi_conductor` | 对 χ = ψ₀ ∘ ℓ，逐坐标检验所有 y ∈ 𝒪 上的 χ(xy) = 1，得到乘法湮灭子恰为 4𝒪。基域上原文的核条件蕴含定理所需的导子条件：取 y = 1 得到一个包含关系，4ℤ₂ 对 ℤ₂ 乘法封闭给出反向包含。 |
| `binary_second_coordinate` | 项目原有的二元泛函在 1 上为 0；若在 ε 上也为 0，则整个泛函为零，与乘法配对的湮灭子定理矛盾。因此 λ(a+bε) = b。 |

`F` 是普通 `def`，底层为 `QuadraticAlgebra ℚ_[2] 2 0`。`noRoot` 由 2 倍整数赋值不可能等于 1 得到；`fieldF`、`algebraF`、`finiteF` 取自该二次代数，`normedF`、`normedAlg` 取自同一谱范数。`varpi = (0,1)`，`ell` 是第二坐标，`psi` 是加性特征沿 `ell` 的复合。新增源文契约在 ψ₀(1) = i 的假设下给出 ψ(ϖ) = i 及全域迹公式。专著后续的秩一矩阵和群阶数表按计划分属后续任务。

计划与成品的证明路径有两处值得区分。素元证明实际使用 DVR 分解和次数公式；模二、模四同构的单射性实际来自有限等势与满射。冻结结论和代表元公式均相同。

## 实例与现场验证

在项目根目录用 `lake env lean -DwarningAsError=true --stdin` 独立核验了以下完整输入，退出码为 0，无输出。

```lean
import Char2Theta
open Char2Theta.Dyadic Char2Theta.Dyadic.RamifiedQuadratic

example (r : ℤ_[2]) (x : F) : r • x = algebraMap ℤ_[2] F r * x := Algebra.smul_def r x
example (r : ℤ_[2]) (x : Integers F) : ((r • x : Integers F) : F) = r • (x : F) := rfl
```

- 实例搜索给出 `Algebra ℤ_[2] F = integersAlgebra F`，作用选择 `(integersAlgebra F).toSMul`。另外用 `rfl` 核验 `normedF.toField = fieldF` 和 `normedAlg.toAlgebra = algebraF`；开启 `SpectralTopology` 后，两条谱范数路径也定义相等。
- `IsScalarTower ℤ_[2] ℚ_[2] F`、有限维、完备、适当和超度量实例均成功合成。整数环的 DVR 实例为 `integersDVR F`。
- 开启 `BorelTopology` 后，F 的可测结构定义等于 `borel F`。秩一函数空间选用 `MeasurableSpace.pi` 和 `Pi.borelSpace_of_subsingleton`；由 `BorelSpace.measurable_eq` 核验所选 σ 代数等于其拓扑的 Borel σ 代数。上述入口均无实例冲突。
- 直接执行 `lake env lean -DwarningAsError=true --stdin < Char2Theta/Section4/RamifiedQuadraticCoefficients.lean`，退出码 0、零诊断。扫描整个模块，`sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by` 均为零命中。

## 冻结契约与运行证据

| 核验项 | 独立核对结果 |
|---|---|
| 冻结清单 | 任务 JSON 与基线内任务记录相同。63 个显式保护文件全部匹配；282 个文件契约中，281 个工作区文件与冻结哈希完全相同。对唯一可编辑模块按 Lean 解析范围替换九个证明体后，独立算得骨架 SHA-256 `a1000928daf467153000ab180c51a84c6c9c99ff7f4d8e99d9f85d1b6ee061d7`，与基线相同。v3 冻结源副本 282/282、可信工具及输入 5/5 哈希匹配。 |
| 旧契约保留 | Round 2 的 `SourceContracts.lean` 共 38,451 字节、88 条 `example`，完整构成现文件的字节前缀。其后 3,982 字节仅追加本轮命名空间的 12 条契约，总计 100 条，包括两项标量检查、相位及原格表示调用。 |
| 项目与历史快照 | `lean-toolchain`、`lakefile.toml`、`lake-manifest.json`、`Audit.lean`、`docs/Char2Theta.pdf` 同时匹配 Round 2 与 v3。前两轮及本任务 v1 的冻结源文件分别 276/276、279/279、282/282 匹配各自清单，可信输入各 5/5 匹配。v2 留存初始化失败记录 `BASELINE_INCOMPLETE`，未生成基线；其三份工具副本与 v3 相同。这四个历史目录内的文件修改时间均早于 v3 冻结。 |
| 顺序进度 | 基线记录 0/9。十份 `STAGE_PASSED` 进度记录依次为 0/9 至 9/9；每份的 `completed` 都是冻结目标顺序的准确前缀，`next` 与下一目标相符。另有目录 `20261212-012559-5135c4af` 仅含两份前置日志，未计作完成记录。 |
| 最终运行 | `20261212-013040-6a08bcfe` 的 `result.json` 为 `VERIFIED`，9 个子进程全部退出 0、无超时。`progress.json` 为 `PROOFS_CHECKED`、9/9、`next = null`，与快照顶层进度逐字节相同。 |
| 覆盖与构建 | 从总入口遍历日志中的导入图，可达 30/30 个项目模块；最终环境含这 30 个模块，9/9 个目标均为指定模块的 theorem。冻结头部核验 9 项均已完成。归档构建成功，共 3,840 jobs；14 条重放的 linter 警告来自早期模块。 |
| 源文语义与公理 | 最终运行以警告为错误重放冻结的源文契约，日志为空、退出码 0。公理日志审计 3,275 个项目声明，含私有及生成声明。九个目标的传递公理均仅有 `propext`、`Classical.choice`、`Quot.sound`。 |

使用 `shasum -a 256` 分别读取工作区、v3 初始快照与最终运行中的系数模块。初始文件保留九个待证证明体，其 SHA-256 为 `7be9f0db7640aee01330f00084a0a5417e89a4ca691ce2daee38f7e21a02cfdf`；最终留档与交付源码的 SHA-256 均为本报告开头所列值。完整构建、契约重放和全项目公理审计采用指定运行的原始日志，本次未重跑 `scripts/check.sh`。[v3 基线](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/baseline.json) · [最终运行结果](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-013040-6a08bcfe/result.json) · [公理审计日志](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/runs/20261212-013040-6a08bcfe/08-audit.log)
