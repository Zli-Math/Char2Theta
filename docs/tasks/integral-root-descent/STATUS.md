# 第二章积分根参数下降与式 (2.4)

原文范围与定理任务见 PLAN.md。36 项验收目标均有完整证明。完整验收及独立审查的交付记录分别见 `VERIFICATION.json` 与 `REVIEW.md`。

## 数学接口

`tauLOperator g` 定义为原 `tauL g`，`tauLOperator_apply` 给出直接相容性；该接口用于避免声明类型中反复展开实际群与表示的强制转换。

- `rootParameter_congr`、`rootRepresentationMod` 复用 mathlib 的主理想商和 `QuotientAddGroup.lift`。
- `latticeLongRoot_add_four`、`latticeShortRoot_add_two`、`latticeShear_add_two` 给出三类格算子的周期性；`tauL_*Root_congr` 连接到原实际表示。
- `integralCanonicalWeyl`、`integralCanonicalNegative*RootHom` 保留实际群中的 Weyl 共轭。`tauL_integralCanonicalWeyl` 包含原 Gaussian 标量，负根的有限作用则是 `D⁻¹ M₋ₜ D`，其中 `D=normalizedLatticeFourier`。
- 五个 `*RootRepresentationMod` 定义及其 `_mk` 定理把有限商的表示与每个整数代表元上的原 `τ_L` 相连。长根参数商为 `A=𝒪/4𝒪`，其余为 `R=𝒪/2𝒪`。
- `tauL_*RootTorus_deepUnit` 对模四为一的整数环单位证明式 (2.4) 的恒等作用；长根、和根均包含相反方向，差根交换指标即可覆盖相反方向。

沿用第一章的有限 dyadic 扩张、导子 (1.2) 及既有可测／Borel 实例。`i≠j` 仅在原短根方向需要；没有增加全局假设。通用下降引理的条件由各实际根族的周期性定理提供。

## 后续范围

尚未证明积分根生成性、命题 2.1 的不可约性、深同余子群整体分裂、式 (2.6) 或命题 2.3。式 (2.4) 的单个环面根词作用不能替代上述结论。

未提交或推送；保留本轮开始时的已有工作区改动。

## 核验范围

完整检查包括陈述与定义契约、12 个项目模块的导入覆盖、`lake build`、最终环境的 36 项目标类型核对及原 `Audit.lean`。v1 初始化超时、v2 证明体修复和独立复核的历史如实保留。另以 35 个 `Iff.rfl` 检查 v1 与 v2 原命题的定义相等，不以符号索引性能诊断代替证明核验。
