# 对象、系数与冻结记录

`levelFourGroupExtension` 直接包装原 `levelFourCentralSign` 和 `levelFourReduction`，不替换中间群。集合截面来自 mathlib 的 `GroupExtension.surjInvRightHom`，右乘单位元提升的逆以归一化。因子集 α 满足 j(α(g,h))s(gh)=s(g)s(h)，值域为原 μ₂。

复系数是乘法群 ℂˣ，不是复数加法群或复向量空间。使用平凡表示 `Rep.trivial (ULift ℤ) G (Additive (ULift ℂˣ))`，将值域嵌入和 cocycle 恒等式送入 `groupCohomology.cocycles₂`，再经 `H2π` 取类。ULift 的标准乘法等价只处理 mathlib 的相同宇宙层级要求；保留任意宇宙的 F，不增加数学假设。

一般中心扩张工具中证明两项事实：更换截面产生 coboundary；若系数嵌入单射、基群中某对元素交换而其提升不交换，则该类非零。实际应用使用既有 `levelFour_exists_sign_commutator` 和 μ₂ 中 −1≠1。正秩条件与原文及此前式 (2.6) 一致。

形式化阶段的基线 1–4 分别记录宇宙约束、显式 universe 命令的检查器上下文限制及参数顺序诊断，均未作为验收通过。基线 5 冻结十五项定理后只填写证明体。最终交付另冻结入口导读和覆盖文档；完整目标类型与证明基线逐项比较。没有修改验收器、依赖或工具链。
