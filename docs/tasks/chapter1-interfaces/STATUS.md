# 第一章统一接口与紧开格表示

本轮范围为原文第一章（PDF 第 2–3 页）的最后接口及 §1.2 的二元型比较。新增内容放回 `Clifford.lean` 与 `DyadicTopology.lean`，项目仍为 10 个主题模块；既有数学对象和定理未修改。

新增的 `Mp`、`metaplecticProjection`、`metaplecticEpsilon`、`omegaPsi`、`metaplecticK` 和 `tauL` 直接引用原实际导出群、投影及作用。证明积分格包含的单射、像和保配对性质，积分辛群的紧开性，实际 metaplectic 投影的 proper 性，`K̃` 的紧开性以及实际群的局部 profinite 性。`tauLInclusion` 把格表示嵌入原 Weil 表示的限制；`tauL_smooth`、`tauL_genuine` 和 `tauL_finrank` 对接光滑性、非平凡核元的负恒等作用及既有维数公式。

同余接口使用原 `Klevel`、`Kuniformizer` 的实际像与投影原像，没有假设或选择群截面。均匀化元层与剩余域约化核的等式已经证明，整数层仍使用 `(2)`、`(4)`。

`IsKType` 复用 Mathlib 的 `Representation.IsIrreducible` 与 `IntertwiningMap`，表达紧群限制中不可约子表示的出现。非零交织映射判据直接复用 Schur 引理；格模型中的不可约出现通过 `tauLInclusion` 传到完整 Weil 表示。该条件没有声称格表示本身不可约，也不含 Bernstein-type 结论。

§1.2 新增各向异性二元型的正交／辛自同构集合等式，双曲二元型的辛而非正交见证，以及两种极化形式的非退化性。有限计算使用 Lean 内核的 `decide`，没有 `native_decide`。

拓扑约定保持上一轮的显式 `derivedIntertwinerTopology`；没有将实际群的算子范数子空间拓扑误认成二重覆盖拓扑。完整 L² 上的酉作用继续沿用原定义，光滑性针对 Schwartz–Bruhat 空间及其格子空间。没有新增局部域、分裂、根提升或不可约性假设。

冻结过程：v1 对 21 项局部接口声明建立外部基线并完成证明体契约检查；v2 增加 4 项二元型声明，去掉新辅助声明的未使用实例，保留 v1 快照。新增定理合计 25 项。交付前采纳独立审查 O1，仅将均匀化元层的注释改为“分别定义”，重新冻结最终版本；数学定义、陈述和证明未改动。最终源文件、构建、目标环境及传递公理检查的原始证据见 `VERIFICATION.json`；独立审查见 `REVIEW.md`。

LSP 使用项目固定的 MCP 0.31.0，由 stdio 客户端连接，保留请求／响应原始日志。最终机械验收使用冻结的外部 checker。独立审查不继承作者对话上下文。

第一章逐项范围见 `COVERAGE.md`。第二章的全部规范根提升公式、一般 Weil 指数阶数及积分根提升生成仍为后续工作；第一章的覆盖状态不包含它们。未提交、未推送。
