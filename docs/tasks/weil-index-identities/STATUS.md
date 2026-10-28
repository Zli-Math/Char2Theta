# §1.3：Weil 指数基础恒等式

日期：2026-10-22。本轮总目标仍是在实际 `LocalIntertwiner F n ψ hψ` 上构造乘法特征
`χ₂`，满足 `χ₂ (localIntertwinerScalar c) = c²`，再推出实际导出核中标量的平方为一。
**该总目标尚未完成。** 本轮交付的是其 Gaussian 算术前置结果，不是条件性平方特征接口。

## 新增内容

全部数学代码加入原有 `Char2Theta/Section1/DyadicWeil.lean`，没有增加 Lean 模块。
保留 Fourier 核 `ψ(2x·y)`、导子条件 (1.2)、Haar 测度和实际交织群的既有定义。
新增四个定义、二十二个定理，任务清单列出二十六个验收目标。

| 内容 | 主要入口 |
| --- | --- |
| 负二次型、可逆线性拉回、对偶型的逆转置公式 | `LocalQuadraticDatum.neg`、`congr`、`congr_dualForm` |
| 转置对合、反射和转置的正 Haar 因子 | `linearTranspose_involutive`、`linearChangeScale_neg`、`linearChangeScale_transpose` |
| `C(-Q)=conj C(Q)`，`γ(-Q)=conj γ(Q)`，`γ(Q)γ(-Q)=1` | `localGaussianIntegral_neg`、`localWeilIndex_neg`、`localWeilIndex_mul_neg` |
| `δ(e)C(Q∘e)=C(Q)`，`γ(Q∘e)=γ(Q)` | `gaussianFunctional_linearChange`、`localGaussianIntegral_congr`、`localWeilIndex_congr` |
| 系数的平方类不变性；平方系数的秩一归一化指数为一 | `localWeilIndex_scalar_mul_sq`、`normalizedRankOneWeilIndex_mul_sq`、`normalizedRankOneWeilIndex_sq` |
| 自对偶 Haar 的坐标乘积与 Fubini | `rankOnePiEquiv`、`latticeFourierScale_rankOne_pow`、`latticeFourierHaar_rankOnePi_map`、`integral_rankOnePi_prod` |
| 对角二次型的截断积分、稳定积分及 Weil 指数乘法性 | `diagonalQuadraticDatum`、`gaussianTruncation_diagonal`、`localGaussianIntegral_diagonal`、`localWeilIndex_eq_div_norm`、`localWeilIndex_diagonal` |
| 标量负号公式，双曲平面 `a x₀²-a x₁²` 的指数为一 | `localWeilIndex_scalar_neg`、`localWeilIndex_hyperbolic_diagonal` |

换元公式区分正平方根 `√δ(e)` 和完整 Haar 模数 `δ(e)`。坐标乘积测度通过原有
`latticeFourierHaar_unique` 识别：两者在 `2𝒪ⁿ` 上的质量一致；积分乘法性复用 mathlib
`integral_fintype_prod_eq_prod`，再结合既有稳定性定理。一般秩的结果包含 `n=0`。

## 仍未证明的环节

1. 任意非退化二次型的判别式平方公式，包括局部 Hilbert 符号所需算术。
2. 辛群开 Bruhat 单元的乘法与表示无关性，以及相应实际交织群特征 `χ₂` 的构造。
3. 由该实际特征推出导出核标量 `c²=1`。正秩的非平凡核元、核恰为 `{±1}`、规范提升
   及完整 Weil 表示也仍未完成。

更小的算术目标是证明 `h(a)=(γ(a x²)/γ(x²))²` 的乘法性 `h(ab)=h(a)h(b)`；
只依赖平方类并不足以推出它。结合对角化后，这将给出后续需要的判别式平方公式。
在固定 mathlib 的局部域、二次型及四元数模块中，本轮没有找到可直接承担这一局部
算术步骤的定理；这不是对所有可能证明路线的穷尽性断言。

对角乘法性尚未封装成任意两个二次型的正交和定理；双曲平面结论针对明确的对角模型。
本轮未把 `χ₂`、Hilbert 公式或核阶数作为额外假设。未使用 `IsSquare (-1)` 的受限版本
替换原目标，也未假定 dyadic Weil 指数均为四次单位根。

参考路线为 [Chinello–Turchetti §4.3、§5](https://arxiv.org/pdf/1309.5181)；其
[Addendum](https://iris.uniroma1.it/retrieve/e3835323-bb4b-15e8-e053-a505fe0a3de9/Chinello_Weil-representation_erratum_2015.pdf)
纠正了 dyadic 情形的单位根阶数。参考公式不是本项目新增的公理。

## 验证与版本

固定 Lean 4.32.0 与 mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`。
Git HEAD 保持 `ce6f2d755f7cf215d2549eae88d4fa5e5203cd9c`。原有工作区改动保留。

候选版本 `DyadicWeil.lean` SHA-256：
`499ece5432d453da4040b3c38d3e32b93d991bb845cfc97816fc46dc0d22bb27`。
原版本 SHA-256：
`ae5bd240ec84f277832ddc6ded4bde03ae019e7833c1711ed0e87e4a8c388835`。
本轮仅该 Lean 文件发生变化；原有数学声明与证明保留。仅增加一个 mathlib 导入，
更新文件开头说明，并追加本轮定义和证明。

保留三个按阶段创建的外部候选基线。第一版完整检查通过；第二版有 LSP 证明诊断；
第三版完整检查的运行标识为 `20261022-165752-6e0a1c45`，结果 `VERIFIED`：
契约、8 个模块的导入覆盖、完整构建、26 个目标的最终类型检查及原有公理审计均通过。
审计覆盖 1618 个项目声明（含私有和生成声明），传递依赖仅有
`propext`、`Classical.choice`、`Quot.sound`。交付源码无 `sorry`、`admit`、
自定义公理或 `native_decide`。末次 LSP 请求检查第 3970 行起的范围，未返回错误或
警告；整文件的有效性依据上述完整构建与审计，不仅依据这次局部诊断。

本轮继续使用项目固定 LSP 的临时 stdio 客户端，原始会话保留。两次 `lean_run_code`
因过期导入未完成，未将其计为成功验证；源码诊断和最终完整检查分别有独立记录。
工具链、依赖锁、checker、`Audit.lean` 未修改。独立审查报告为同目录 `REVIEW.md`。
实际项目的安装验收与持久证据路径在 `VERIFICATION.json` 中记录。未提交、未推送。
