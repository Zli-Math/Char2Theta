# §1.3：原实际导出群的精确二符号核

日期：2026-10-28。本次在原 `DyadicPfister.lean` 与 `DyadicMetaplectic.lean`
中继续证明，沿用实际交织群、导出子群、导子条件 (1.2)、Fourier 符号及自对偶测度。
未增加主题模块，未提交或推送。

## 已完成的数学内容

1. 在任意特征二有限域构造 `t²+t+c` 无根的参数，并证明非平凡加法特征的
   二元和 `Σχ(x²+xy+cy²)=−q`。复用 mathlib 的 Frobenius 自同构、
   有限集合单射/满射等价及非平凡加法特征求和。
2. 用 Haar 平移不变性建立整数格上的有限剩余平均公式。导子条件诱导
   `z↦ψ(4z/ϖ)` 的非平凡剩余特征；由已有 Fourier–Gaussian 对偶公式证明
   对偶相位在 `2𝒪²` 平凡时，Gaussian 常数等于整数格上的积分。
3. 将 `x²+xy+cy²` 作为既有非退化对角数据的线性换元，计算系数 4 与
   4/ϖ 时的指数分别为 1 和 −1。由平方类不变性和对角乘法公式得到
   `exists_rankOneWeilDefect_neg_one`，没有把各向异性参数当成最终假设。
4. 将原实际算子的 Gaussian 关系映入 mathlib 的交换化群。上根在交换化中
   平凡，故每个对角 Weil 指数的乘法缺陷都是原导出群中的标量。
   在一个坐标放入上述负缺陷，得到 `localIntertwiner_neg_one_mem_derived`。
5. 结合已有的导出标量平方为一，证明 `localIntertwinerScalar_mem_derived_iff`。
   定义 `derivedIntertwinerEpsilon`，证明其投影为一且不等于单位元；
   `derivedIntertwinerProjection_ker_eq_pair` 给出核恰为 `{1, ε}`，
   `derivedIntertwinerEpsilon_apply` 证明完整 L² 上的作用为 `−Id`。

最终群论结论只要求原文已有的正秩 `0<n`，适用于任意原有 dyadic 域和满足 (1.2)
的特征；辅助秩一空间的 Borel 实例在证明内部构造。秩零不在两元素核定理范围。
既有满射性、中心性及本次精确核共同给出到完整辛群的二元素中心扩张，
没有用平方特征的核替换原导出群。

## 范围与验证

本次完成所要求的负恒等元和精确核目标。原文全部规范提升、统一的 `ωψ`／`τ_L`
接口及 `K`-type 条件仍待继续；没有证明拓扑覆盖性质，不宣称 §1.3 整体完成。

外部快照 v1–v6 的声明变化见 `PLAN.md`，目标清单为
`harness/tasks/derived-sign.json`。证明增量使用固定 Lean LSP；完整验收按
契约、静态覆盖、构建、环境目标类型、原 `Audit.lean` 的顺序执行。
结果见 `VERIFICATION.json`，独立审查见 `REVIEW.md`，审查版本及交付版本
分别由 `REVIEW_TARGET.sha256.json` 与 `DELIVERY.sha256.json` 固定。
