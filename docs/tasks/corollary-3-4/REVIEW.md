# 推论 3.4 独立审查

**结论。** 式 (3.6) 四个群阶和式 (3.7) 的群同构及二秩与 2026-10-09 版原文第 8 页相符。表示核取在模四有限覆盖上。README 的第三章模块清单、文件数与总入口已复核，现与项目一致。

**版本与范围。** Git `288ff63f6711a7eff0ad44c3617587c31714f940` 的工作树，Lean `4.32.0`，Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`。基线为上次交付 `char2theta_relative_orders_20261114/delivery/source`。本次 `Char2Theta/Section3/GroupOrders.lean` 的 SHA-256 为 `d891c2b6566c326570b4ca2d524821519873daab18077b80e10d753027eda8f7`，`harness/SourceContracts.lean` 为 `8171ece45e3883a2667296b1f7657658812adcae1c49a99bd9bcb8fe7d453db4`。

**数学核查。**

- `symplectic_card_finite_field`（`GroupOrders.lean` 第 356 行）对 `Matrix.symplecticGroup (Fin n) k` 取基数。矩阵行与具有标准 Gram 矩阵的有序族构成双射。去掉首对双曲向量时，两向量的选择数分别为 `q^(2m+2)−1` 和 `q^(2m+1)`，剩余非退化正交补的维数是 `2m`。递推得到 `q^(n²) ∏_{j=1}^n (q^(2j)−1)`，覆盖特征二和原文剩余域。另三个群阶的声明及证明体逐字保留。
- `levelFourTau_ker_sq`（第 445 行）将核元素提升至整覆盖，由单位算子的模二约化与 `(1+2C)²=1+4(C+C²)` 确定提升的平方属于 `levelFourSharp`。此群是原格表示的核与模四同余原像的交。因此 `levelFourExtension = metaplecticK ⧸ levelFourSharp` 上的 `levelFourTau` 的每个核元素平方为一。
- `corollary_3_4_kernel`（第 504 行）用有限性和平方恒等式赋予核 `ZMod 2` 向量空间结构，再用有限基给出乘法群同构。阶数比较使用下降表示的实际像 `G`、有限覆盖 `E` 与 `|E|=|G|·|ker|`。`f` 是剩余域对 `𝔽₂` 的次数，`q=2^f`，`D=n(2n+1)`，`(e+1)/2` 的自然数整除给出 `⌈e/2⌉`。奇分歧的标量阶为四，偶分歧为二，故 `r=f(eD−2n⌈e/2⌉)−1_{e 为奇数}`。原文用例以 `Odd e` 写出奇性指标，从有限扩张、正秩与导子 (1.2) 调用；现有实例提供谱范数与 Borel 结构。
- 直接枚举 `MJMᵀ=J` 的矩阵，`Sp₀(𝔽₂)`、`Sp₂(𝔽₂)`、`Sp₂(𝔽₃)`、`Sp₄(𝔽₂)` 的阶依次为 1、6、24、720。按 `|E|/|G|` 单独核算，`n=1` 且 `(e,f)=(1,1),(1,2),(2,1),(3,2)` 时，核的二秩依次为 0、1、4、9。

**Lean 与基线。** 独立编译 `lake env lean -o <临时目录>/GroupOrders.olean Char2Theta/Section3/GroupOrders.lean` 成功。`lake env lean harness/SourceContracts.lean` 从 `import Char2Theta` 重放 44 个原文用例成功，从同一入口另行验证 `Sp₄(𝔽₂)` 的阶恰为 720。对三条新定理逐个执行 `#print axioms`，传递依赖均为 `propext`、`Classical.choice`、`Quot.sound`。基线的 18 个数学文件中 17 个逐字相同，`GroupOrders.lean` 更新导读并追加声明。总入口只改导读，原有 42 个原文用例全部保留。`Audit.lean`、工具链、依赖锁和检查程序逐字相同。独立运行 `lake env lean Audit.lean` 成功，覆盖 2,695 个公开、私有及自动生成的声明，全部传递公理均在上述三项之内。

**问题分级。** 当前未发现影响数学结论、Lean 声明或原文调用的缺陷。可选的小幅简化位于 `GroupOrders.lean` 第 460–462 行。Mathlib 的 `Commute.of_orderOf_dvd_two` 配合 `orderOf_dvd_of_pow_eq_one` 可替代局部交换律计算。已在独立 Lean 文件验证，对平凡核同样适用。此项仅影响局部证明长度。
