# §1.3：任意双 Pfister 型的 Weil 指数平方公式

日期：2026-10-28。沿用原有 dyadic 域、导子条件 (1.2)、Fourier 核
`ψ(2x·y)`、自对偶 Haar 测度和振荡积分定义。本轮优先目标为
`γ(⟨1,-a,-b,ab⟩)²=1`，系数为任意 `a,b : Fˣ`。

## 已完成的数学内容

新增 `DyadicPfister.lean`，承接既有分析与极化估计。文件开头有导读，
总入口直接导入该链的终点；既有 Lean 模块的定义和证明未改动。

1. `finiteField_anisotropic_finrank_le_two`：复用 mathlib 的
   Chevalley–Warning 定理及 `QuadraticMap.toBilin`，证明有限域各向异性型
   维数至多 2，包含剩余特征 2。
2. `anisotropicIntegerLattice_isLattice`：证明 `L={x | ‖Q(x)‖≤1}`
   是有限生成并张成原空间的整数格。有限生成性由极化配对嵌入有限自由模得到。
3. `exists_residue_quadratic`：利用双线性伴随矩阵降模极大理想，验证剩余型
   与每个整数坐标提升的相容性；不在特征 2 使用除以 2 的极化公式。
4. `anisotropic_dimension_le_four`：第一剩余型的零点构成子空间，其补空间
   维数至多 2。该零点空间的基提升后，将型除以一次均匀化元，得到第二个
   各向异性剩余型，维数亦至多 2。由两层维数相加得到局部维数界。
5. `pfister_represents_neg_one`：各向异性时使用五维型 `Q ⊥ ⟨1⟩` 的
   各向同性；各向同性时使用非退化极化配对。两种情况均推出 `Q` 表示 −1。
6. `localWeilIndex_pfister_sq`：在 mathlib 四元数代数 `(a,b)` 中，
   范数为 −1 的四元数左乘给出 `Q ≃ −Q`。再使用原有换元不变性及
   `γ(Q)γ(−Q)=1`，得到任意系数的平方公式。
7. `rankOneWeilSquare_mul` 和 `rankOneWeilSquareHom`：证明用户指定的
   `h(a)=(γ(ax²)/γ(x²))²` 乘法性并封装为 `Fˣ →* unitary ℂ`。
   平方类不变性进一步给出 `h(a)²=1`、归一化秩一指数四次方为一，
   以及既有缺陷 cocycle `κ(a,b)=γ̃(a)γ̃(b)/γ̃(ab)` 取值为 ±1。
8. `localWeilIndex_diagonal_sq`：对任意维数（含 0），证明
   `γ(⟨aᵢ⟩)²=γ(⟨1⟩)^(2n) h(∏aᵢ)`。
   `linearChangeWeilSquare` 将 `h` 与 mathlib 的行列式同态复合，
   得到线性换元群上的单位圆值特征。

前四项中各向异性是辅助引理的明确输入；最终 Pfister 与 `h` 定理没有这个假设。
本轮还去掉了不必要的跨维数可测实例参数；辅助四维空间在证明内部采用标准 Borel 结构。

## 尚未完成

`linearChangeWeilSquare` 仅定义在线性换元群上。构造整个实际
`LocalIntertwiner` 上的平方特征，还需要一般辛元素复合下的相容关系，
或等价的完整群呈示／cocycle 比较证明。现有非退化 Gaussian Bruhat 公式和
对角型平方公式尚未提供这个全群构造。

因此本轮尚未证明实际导出核的所有标量满足 `c²=1`，也未证明正秩时
`−Id` 属于导出群。核恰为 `{±1}`、全部规范提升以及 §1.3 的完整目标仍未完成。
这里的二符号 cocycle 定义域是 `Fˣ × Fˣ`，不能据此直接认定实际交织群核为二阶。

## 工作流与验收

按项目 skill 先形式化并冻结外部基线，再逐个补写允许的证明体。
保留 v1、v2、v3 基线及原始文件快照；v3 的陈述调整记录于 `PLAN.md`。
固定 Lean 4.32.0 和原 mathlib 提交；没有改动工具链、依赖锁、checker 或 `Audit.lean`。
验证和独立审查结果分别保存在 `VERIFICATION.json` 与 `REVIEW.md`。
未提交，未推送。
