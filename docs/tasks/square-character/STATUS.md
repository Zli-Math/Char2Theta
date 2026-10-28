# §1.3：实际交织群的平方特征

日期：2026-10-28。沿用原 `LocalIntertwiner`、导出群、完整辛矩阵群、
导子条件 (1.2)、正号 Fourier 核 `ψ(2x·y)` 和既定自对偶 Haar 测度。
本次没有修改此前 Lean 模块中的定义或证明，没有提交或推送。

## 已完成的数学内容

新增一个主题模块 `DyadicMetaplectic.lean`，由总入口导入。

1. 复用 mathlib 的非退化二次型对角化，得到任意原有 `LocalQuadraticDatum`
   的平方公式 `γ(D)²=γ(⟨1⟩)^(2n) h(det D.polarEquiv)`。
2. 用行列式多项式和域的无限性，证明有限多个辛矩阵存在共同的对称主元。
   由此证明可逆下左分块区域满足群延拓所需的有限交集性质，并通过原投影满射性
   将性质传递到实际交织群。
3. 证明区域内每个实际交织元可写成 `c·U(Q)L(e)WU(R)`，标量与三个参数唯一。
   原完整 L² 上的算子等式给出正规词乘法律；中间二次型非退化性由乘积仍在区域内推出。
4. 在该区域定义平方值 `c²·h(det e)·γ(standard n)⁻²`。
   `localWeilScalar_bruhat_square` 验证 Gaussian 标量与负号，
   `localIntertwinerBigCellSquare_mul` 证明区域上的乘法律。
5. `exists_hom_of_thick_chart` 将这个乘法律延拓到整个原群，得到
   `localIntertwinerSquareCharacter : LocalIntertwiner →* unitary ℂ`。
   `localIntertwinerSquareCharacter_scalar` 证明标量限制为 `c↦c²`。
   最终接口不要求辅助秩一空间的可测实例；证明内部使用标准 Borel 结构。
6. 复用 mathlib 的交换子群包含于交换目标同态之核，证明
   `localIntertwinerDerived_scalar_sq`。结合原有导出核标量性，
   `derivedIntertwinerKernel_eq_one_or_neg_one` 给出核包含于 `{±1}`。
7. 原导出投影满射性进一步给出平方特征的唯一性；它在全部已构造的上根提升上取值一。

所有最终结论对任意秩成立，没有加入分裂性、各向异性或新的算术假设。
没有假设未归一化的 Weil 指数四次方为一；所用阶数约束是此前已证的归一化秩一公式。

## 尚未完成

还没有证明正秩时 `−Id` 属于原实际导出群。当前结果是核包含于两符号，
不能因此宣称核恰为 `{±1}`，也没有用平方特征的核替换原导出群。
原文的完整二重覆盖、全部规范提升识别及 §1.3 整体完成仍有待推进。

## 验证与审查

任务文件为 `harness/tasks/square-character.json`。每次新增声明或更改上下文之前
建立新的外部快照，版本差异记录在 `PLAN.md`；旧快照保留。
通过固定版本的 Lean LSP MCP 检查增量证明。少数长证明使用有限的声明级
heartbeat 上限；未禁用内核检查、原有审计或契约检查。

完整机械验收结果见 `VERIFICATION.json`；独立审查范围、结论和验证限制见
`REVIEW.md`，交付文件哈希见 `DELIVERY.sha256.json`。
机械验收与独立审查不等同于 §1.3 全部数学目标完成。
