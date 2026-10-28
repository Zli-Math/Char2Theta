# §1.3：Pfister 平方公式的局部算术准备

日期：2026-10-27。原始目标是对任意 `a,b : Fˣ` 证明
`γ(⟨1,-a,-b,ab⟩)²=1`，然后证明 `h(a)=(γ(ax²)/γ(x²))²` 的乘法性。
**本轮没有完成这两个目标。** 新增三个局部算术辅助定理，未增加目标的假设，
未以条件性公式冒充一般结论，也未引入任何外部数学公理。

## 已形式化的内容

所有新增定理放在 `DyadicWeil.lean` 的末节，不增加 Lean 模块或新的数学定义。
保持既有 `NormedField F`、`NormedAlgebra ℚ_[2] F`、`FiniteDimensional ℚ_[2] F` 条件，
复用 `DyadicCharacter.lean` 的完备性和非阿基米德实例。

- `exists_small_quadratic_root`：若 `‖c‖<1`，存在 `t` 满足 `t²-t+c=0` 且 `‖t‖≤‖c‖`。
  在闭球 `‖t‖≤‖c‖` 上，`t↦t²+c` 将该球映入自身，Lipschitz 常数为 `‖c‖<1`；
  使用 mathlib 的 `ContractingWith.exists_fixedPoint'` 取得根，包含 `c=0`。
- `anisotropic_polar_norm_sq_le`：对任意 `F`-模上的各向异性二次型 `Q`，
  `‖Q(x+y)-Q(x)-Q(y)‖² ≤ ‖Q(x)‖‖Q(y)‖`。若不等式失败，
  令 `B=Q(x+y)-Q(x)-Q(y)`、`c=Q(x)Q(y)/B²`，前一定理给出小根 `t`。
  由 `Q(x-(B/Q(y))t y)=0` 和各向异性得到 `1=2t`，与 `‖2t‖<1` 矛盾。
  极化项采用 mathlib 的 `QuadraticMap.polar`，**没有除以二**。
- `anisotropic_norm_add_le_max`：在同样条件下，
  `‖Q(x+y)‖ ≤ max(‖Q(x)‖,‖Q(y)‖)`。由极化估计及域的非阿基米德不等式推出。

辅助引理的各向异性条件用于后续四元数除环分支；本轮并未假设所有 Pfister 型
均各向异性。没有改变 `localWeilIndex`、`rankOneWeilSquare`、Haar 测度、
导子、Fourier 符号或实际交织群。

## 剩余阻塞与查证范围

既有 `rankOneWeilSquare_mul_iff_pfister_sq` 仍只给出等价归约。所考察的一条充分路线是：
证明四元数范数型 `P=⟨1,-a,-b,ab⟩` 表示 `-1`，再由范数乘法构造 `P` 与 `-P`
的线性等距关系。结合既有 `localWeilIndex_congr`、`localWeilIndex_neg` 和模长为一
即可推出平方公式。本轮新增的非阿基米德估计为其赋值步骤提供准备；
**尚未形式化一般四元数范数表示 `-1`、相关剩余域与范数提升，也没有构造所需等距。**

局部算术的文献路线参见 John Voight,
[Quaternion algebras over local fields, §13.3–13.4](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_13)。
文献结论仅用于规划，不作为 Lean 假设或公理。

已检查固定 mathlib 的二次型、四元数、局部域、Hensel 和 Chevalley–Warning 相关模块，
没有找到可直接应用于当前目标的现成定理；这不表示穷尽了所有外部形式化。
另核查 [roed-math/gq2-lean](https://github.com/roed-math/gq2-lean)，
版本 `3c7b1abaf04ec8424decc2b1eb1b91bfe0ce5a33`：一般有限 dyadic 扩张的
`hilbertSymbol_normCriterion_finiteDyadic` 位于 `GQ2/Foundations/Axioms.lean`，
`LiteratureInputs` 将其列为输入条件；不能用于本任务。`UnitNormIndex.lean` 的核心结果
还带 `LocalReciprocity`、`DyadicUnitFiltration` 参数；
`UnramifiedQuadraticNorms.lean` 的单位范数结论需要已建立的非分歧条件。
没有复制、导入该外部项目的代码，也没有修改本项目依赖。

## 验收范围

先在外部 `trusted-v1` 冻结三个辅助陈述，再只修改所列证明体。
版本为 Lean 4.32.0、mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`。
验收结果以 `VERIFICATION.json` 为准，独立审查见 `REVIEW.md`。
机械检查通过仅能证明交付的辅助定理，不能表示两个原始目标已经完成。
保留本轮开始时已有的未提交修改；未提交、未推送。
