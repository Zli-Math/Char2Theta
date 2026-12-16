# §3.1 的完整 Pauli 商群

式 (3.1) 已形式化：`FullPauli` 是实际中心特征核商；`fullPauli_exact` 配合两端映射的单射性与满射性给出标签正合列，`fullPauli_center_eq` 和 `fullPauliCenterEquiv` 识别整个中心为 μ₄，`card_fullPauli` 证明 |P_full|=4q^(2en)。

`latticeHeisenbergRepresentation_ker` 证明原格作用的核恰为嵌入的 ker χ。`fullPauliRepresentation` 因此是原 Schrödinger 格作用的忠实下降，且拉回公式和字面复标量作用均已证明。这使式 (3.1) 与实际算子联系起来，而非只构造具有相同阶数的抽象群。

没有增加非分歧、正秩、字符核等于4𝒪或作用忠实等假设。复用 mathlib 的商群泛性质、群同构与计数，以及项目已有的导子字符配对非退化性。仍未覆盖标准 dn-qubit Pauli 同构、式 (3.2) 和后续 Weil 正规化结论。本轮不宣称完成第三章全部内容；使用经典选择，不提供可执行群枚举。

机械验收记录见 VERIFICATION.json，独立审查见 REVIEW.md。没有提交或推送。
