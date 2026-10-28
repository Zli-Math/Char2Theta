# §1.3：秩一平方指数的二元关系与乘法性缺口

日期：2026-10-22。用户目标为证明 `h(a)=(γ(ax²)/γ(x²))²` 的一般乘法性，
再构造原有实际交织群上的平方特征并推出实际导出核标量 `c²=1`。
**这三个目标尚未完成。** 本次新增的是二元换元关系和一个精确的等价归约，
没有把待证算术结论作为假设来构造所谓的平方特征。

## 新增数学内容

全部代码加入原有 `DyadicWeil.lean`，增加三个定义和十二个定理，不增加 Lean 模块。
保持原有局部域、导子条件、Fourier 核 `ψ(2x·y)`、Haar 测度和交织群定义。

- `LocalQuadraticDatum.ext_form`：由二次型确定其极化同构。
- `binaryDiagonalChange`、`diagonalQuadraticDatum_binary_congr`：显式可逆换元
  `(x,y) ↦ (x+by,x-ay)`，把 `⟨a,b⟩` 拉回为 `⟨a+b,ab(a+b)⟩`。
- `localWeilIndex_binary_add`：当 `a,b,a+b` 非零时，
  `γ(a)γ(b)=γ(a+b)γ(ab(a+b))`。这里 `γ(a)` 简记现有的 `γ(ax²)`。
- `rankOneWeilSquare`：定义用户指定的 `h`，证明 `h(1)=1` 和模长为一。
- `rankOneWeilDefect`：令 `g(a)=γ(a)/γ(1)`，定义
  `κ(a,b)=g(a)g(b)/g(ab)`，证明模长为一、cocycle 恒等式、
  `κ(a,-a)=1` 和 `a+b=1` 时的 Steinberg 关系 `κ(a,b)=1`。
- `localWeilIndex_pfister_mul_defect`：对 `P(a,b)=⟨1,-a,-b,ab⟩`，证明
  `γ(P(a,b)) κ(a,b)=1`。
- `rankOneWeilSquare_mul_defect`、`rankOneWeilSquare_mul_iff_pfister_sq`：证明
  `h(a)h(b)=h(ab)κ(a,b)²`，并证明逐对等价
  `h(ab)=h(a)h(b) ↔ γ(P(a,b))²=1`。

二元公式使用原有换元不变性及对角乘法性；四维公式使用原有负号共轭公式及模长为一。
非零性由现有范数结论取得，除法消去由 mathlib 的域正规化验证。二元积分证明内部
采用标准 Borel 结构，没有向秩一恒等式增加二维可测空间参数。

## 未完成的算术步骤

现有证明没有给出所有 `a,b : Fˣ` 的 `γ(P(a,b))²=1`。只依赖平方类、满足二元关系
或满足 cocycle 恒等式，都未在本项目中提供这一结论。新等价定理明确显示：它正是
当前一般乘法性问题，而不是已经解决的问题。

已检查固定 mathlib 的二次型、四元数、局部域及 Gauss sum 模块；本轮没有找到可直接
使用的局部四维型分类、四元数约化范数满射或 Hilbert 符号定理。这不是穷尽性断言。
Mathlib 有限域二次特征的 Gauss sum 平方公式也不直接适用于这里的 dyadic 局部积分。

参考 [Chinello–Turchetti §4.3](https://arxiv.org/pdf/1309.5181) 的路线需要四维范数型
的算术与指数计算；另一条可能路线是证明这些型与其负型等距后使用共轭公式。
本轮没有完成任一路线。原文的
[dyadic Addendum](https://iris.uniroma1.it/retrieve/e3835323-bb4b-15e8-e053-a505fe0a3de9/Chinello_Weil-representation_erratum_2015.pdf)
已修正未归一化指数的单位根阶数，不能使用“所有指数四次方为一”代替所需证明。

在此算术结论之后，仍需在实际 `LocalIntertwiner` 上证明相应归一化的乘法相容性，
构造标量限制为 `c ↦ c²` 的同态，才能利用导出群被交换目标消去来约束核。
本轮没有改动 `LocalIntertwiner`、`localIntertwinerDerived` 或既有核定理。

## 版本与验收

固定 Lean 4.32.0、mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`。
以本轮开始时的工作区为原始版本，保留全部已有未提交改动。
先冻结第一版并完成局部证明诊断与契约检查，再返回形式化阶段，删除纯代数二元型
等式不需要的有限维实例参数，另建第二版；原始基线均保留。

局部 LSP 对本次追加部分的最终诊断没有错误或警告。完整 checker、公理审计和
独立审查记录见 `VERIFICATION.json` 及 `REVIEW.md`；单项诊断不替代完整验收。
未修改工具链、依赖锁、验收程序或原有 `Audit.lean`。未提交、未推送。
