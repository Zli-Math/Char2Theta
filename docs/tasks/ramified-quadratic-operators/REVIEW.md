# 分歧二次域秩一算子独立审查

**PASS。** 2026-12-12 独立核对了 `ramified-quadratic-operators` 的 v2 冻结快照、工作区源码和最终运行 `20261212-134944-48a992af`。六个定义、九个定理均符合专著 §7.2 第 23 页及冻结计划。严重、高、中、低等级缺陷均为 0。

目标文件的 SHA-256 为 `4b41313ccef170efe8fe136ff1df588fa443fd7bd378ede65180f61a164249f3`。工作区、首次 9/9 检查点以及完整验证运行保存的三份源码逐字节相同。[目标文件](../../../Char2Theta/Section4/RamifiedQuadraticOperators.lean) · [最终运行的源码副本](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134944-48a992af/source/Char2Theta/Section4/RamifiedQuadraticOperators.lean)

## 数学与实例

原文取 $F=\mathbb Q_2(\varpi)$、$\varpi^2=2$、$n=1$，并用 $\psi(a+b\varpi)=\chi(b)$，其中 $\chi(1)=i$。上游系数模块用二次代数实现此域，以第二坐标定义特征并证明其导子。目标中的 `varpiInt` 是该域中 $\varpi$ 的整数环元素。依次展开 `orderedPoint`、`orderedSpace` 和 `orderedMatrix`，矩阵第 $i,j$ 项就是对第 $j$ 个格 delta 函数施加算子、再于第 $i$ 个标签求值。`longGate` 是实际表示 $\tau_L$ 的正长根像，`fourierGate` 是同一格空间上归一化 Fourier 线性等价对应的单位。[专著第 23 页](../../Char2Theta_monograph_68p.pdf#page=23) · [冻结计划](PLAN.md) · [系数模块](../../../Char2Theta/Section4/RamifiedQuadraticCoefficients.lean)

| 定理 | 独立核对结果 |
|---|---|
| `orderedPoint_spec` | 四个标签按 $2a+b$ 排列，整数代表元依次为 $0,\varpi,1,1+\varpi$。 |
| `long_one_matrix`、`long_varpi_matrix` | 对 $x=a+b\varpi$，$x^2$ 和 $\varpi x^2$ 的第二坐标依次为 $2ab$ 和 $a^2+2b^2$。四个指数分别为 $(0,0,0,2)$ 与 $(0,2,1,3)$，得到对角 $(1,1,1,-1)$ 和 $(1,-1,i,-i)$。delta 求值给出全部非对角零项。 |
| `fourier_matrix` | 按同一基序，$2H$ 的四行依次为 $(1,1,1,1)$、$(1,1,-1,-1)$、$(1,-1,1,-1)$、$(1,-1,-1,1)$。逐项符合 $(-1)^{ad+bc}$；四个标签给出正归一化因子 $1/2$。 |
| `gate_relations`、`lower_gate` | 从原页公式独立生成矩阵，用有理数精确乘法复算得 $H^2=I$、$D_1HD_1HD_1=H$。负根在任意整数参数 $t$ 上的算子为 $H^{-1}D_{-t}H$，次序与表示作用一致。 |
| `canonical_weyl_gate` | 秩一规范提升等于 $x_+(1)x_-(-1)x_+(1)$；该词在 $\tau_L$ 下恰等于 $H$。因此相位为 1，而且该词给出了 $H$ 在实际像中的原像。 |
| `long_gate_coordinates` | 模四取两个坐标 $a,b\in\{0,1,2,3\}$，同时得到 $t\equiv a+b\varpi\pmod{4\mathcal O}$ 与 $D_t=D_1^aD_\varpi^b$。证明同时使用参数下降与正长根的加法性。 |
| `latticeWeilImage_eq_closure` | 左端按定义是 $\tau_L$ 在原格空间可逆自映射群中的像。一个包含方向给出两个正根及 Weyl 词的原像；另一个方向用整根生成定理、模四坐标及负根公式，秩一时其余根族的异指标条件为空。结论是实际子群等式。 |

目标源码中 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by` 的命中数均为 0。在 `import Char2Theta` 后按模块索引读取 Lean 的实例扩展，目标模块导出的注册条目为 **0**，涵盖全局和 scoped 实例。独立探针还核对了域与范数域投影、代数与范数代数投影、整数环嵌入前后的 $\mathbb Z_2$ 标量作用，以及秩一函数空间的 Borel 可测结构。这些实际入口的实例冲突为 0。

## 冻结文件及原文契约

| 对象 | 核对结果 |
|---|---|
| 任务与源码 | 任务 JSON 与基线中的任务对象完全相同。九个可编辑证明对应九个目标，均属同一模块。六个定义和九个命题头与计划一致。用最终解析日志中的九段证明范围重算，冻结骨架 SHA-256 为 `bbbba1896c81706c91f8dfd0ff6a2c62d5ede6bfd221ae6fe9e97f3d99adfa32`，与清单相同。 |
| v2 保护 | 逐文件复算 SHA-256，任务显式保护文件 65/65、工作区冻结全文文件 284/284、初始快照源码及资产 285/285、可信验收文件 5/5 均匹配。逐项覆盖 `lean-toolchain`、`lakefile.toml`、`lake-manifest.json`、`Audit.lean`、`docs/Char2Theta.pdf` 和 68 页原文。初始快照保留待证证明体，最终源码由运行目录单独保存。 |
| `SourceContracts.lean` | Round 3 v3 的全部 42,433 字节（812 行、100 个 `example`）是当前文件的精确前缀。追加 3,297 字节、10 个 Round 4 用例，总数 110。新增用例从总入口调用，涵盖任意算子的 delta 矩阵元、实际门、Weyl 原像、模四参数及像等式。完整文件 SHA-256 为 `874bf9e69a65a3fcac7a0c8a7b2008631b837cba9da105d5099beafa59173802`，与 v2 冻结副本一致。 |
| 旧快照 | 对其余 153 份现存基线清单复算，34,181 个存档源码／资产条目及 516 个可信文件条目全部匹配。三个早期状态未保存源码树。系数轮 v2 的初始化记录为 `BASELINE_INCOMPLETE`，无基线清单；其三份验收工具与现存冻结副本逐字节相同。旧快照中未发现晚于本轮冻结时间的文件修改记录。 |

[v2 基线清单](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/baseline.json) · [Round 3 v3 契约](../../../../review/char2theta_ramified_quadratic_coefficients_v3_20261212/prove/source/harness/SourceContracts.lean) · [当前契约](../../../harness/SourceContracts.lean) · [总入口](../../../Char2Theta.lean)

## 检查点与完整验证

逐份读取 `progress.json` 并比较对应运行保存的证明体。正式进度依次为 **0/9、1/9、2/9、3/9、4/9、5/9、6/9、7/9、8/9、9/9**。每一步只改变下一个冻结目标的证明体，`completed` 与 `next` 均符合顺序。首次 9/9 为 `20261212-134912-0c81406f`。另有初始化的 0/9 记录，以及目录 `20261212-134243-14df8870`，后者只留下两个导入相关日志，未产生检查点。

最终运行 `20261212-134944-48a992af` 的 `result.json` 为 **VERIFIED**，九个子进程均退出 0、无超时。其 `progress.json` 与快照顶层最后一次发布的进度文件逐字节相同，记录 `PROOFS_CHECKED`、9/9、`next = null`。[最终结果](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134944-48a992af/result.json) · [最终进度](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/runs/20261212-134944-48a992af/progress.json)

| 验收阶段 | 日志与复核结果 |
|---|---|
| 契约及静态覆盖 | 冻结骨架和保护文件匹配。从总入口重建导入闭包，覆盖 31/31 个交付模块。 |
| 构建及最终环境 | `lake build` 完成 3,841 个作业。最终环境含全部 31 个交付模块及本轮 9 个目标；冻结类型由 `Kernel.isDefEqGuarded` 核对。构建日志重放了四个冻结旧模块的 14 条警告。 |
| 原文语义 | 从可信快照运行 `SourceContracts.lean`，启用 `-DwarningAsError=true`，退出 0。 |
| 公理 | `Audit.lean` 审计 3,336 个项目声明，包括私有及生成声明。仅出现 `propext`、`Classical.choice`、`Quot.sound`。本轮九个定理的逐项记录也均在该白名单内。 |

本次独立执行了 `shasum -a 256`、逐字节与清单摘要比对、矩阵精确乘法，以及用项目固定的 Lean 4.32.0 运行的 `lean -DwarningAsError=true Char2Theta/Section4/RamifiedQuadraticOperators.lean` 和 `lean -DwarningAsError=true --stdin` 总入口实例探针。单文件检查无诊断，两个 Lean 检查均退出 0。完整验收采用上述 v2 封存日志，本次未重跑 `scripts/check.sh`。
