# 对象与冻结记录

原文是 PDF 第 6 页 §3.1 式 (3.1)。令 Q=H_L/N_L，j 为已有的 A 中心嵌入，χ 为原导子字符的 μ₄ 值同态。`heisenbergCentralKernel` 是 mathlib 子群像 j(ker χ)，`FullPauli` 是实际群商 Q/j(ker χ)。`fullPauliCenter` 由满射 χ 的泛性质分解商映射与 j 的复合；`fullPauliLabel` 用 `QuotientGroup.lift` 下降原模二标签。

商群的中心可能增大，故不能只由 Q 的中心结论推出式 (3.1)。本轮证明交换子落入中心核当且仅当标签为零：交换子标量是 ψ(2⟨v,w⟩)，分别取单坐标测试向量，并用已有 `characterModTwo_annihilator`。这同时支撑中心识别和原格表示核的计算。中心字符的忠实检测用原零标签 delta 函数在零点的值 1，不加入非零向量假设。全部结论也涵盖 n=0。

阶数用 mathlib 的子群阶乘指数公式、同态核指数公式和复四次单位根计数，结合已有 |R|=q^e。格作用直接下降原 `latticeHeisenbergRepresentation`；没有另设抽象作用或假设其忠实。保持任意分歧程度及原导子条件。

基线 1 冻结十四项定理；证明阶段只修改这些证明体。随后返回形式化阶段，删除三个纯代数辅助定理的未使用有限维假设：`latticeHeisenbergCenter_mem_centralKernel`、`fullPauliLabel_surjective`、`latticeHeisenberg_commutator_detects_label`。十四个证明体不变，声明得到加强；添加模块内容说明及覆盖记录后另建基线 2。旧基线及验收记录保留，最终交付另行冻结并全量验收。既有声明、证明、工具链、依赖、验收器和 Audit.lean 不作修改。
