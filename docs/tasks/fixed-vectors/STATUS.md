# 固定向量与有限扩张

`levelFourSharp_fixed_iff` 给出命题 2.3。深长根固定性使 ψ(4uyᵢ²)=1 对所有整数 u 成立，由导子条件得到 yᵢ² 整，再由 `IsIntegral.of_pow` 得到 yᵢ 整。分裂子群正规，标准 Weyl 元素将其固定向量送到固定向量，因此 Fourier 变换也有整数支撑。既有 Fourier 平移公式给出 2𝒪ⁿ 周期性。反向包含直接使用原 `tauL` 的核。

`exists_anticommuting_root_parameters` 使用已有的非平凡剩余域特征和新证的 Frobenius 伴随参数。`negativeLongRoot_lattice_translation` 在原格空间上识别负长根的作用为平移，使用原正号 Fourier 核。`levelFour_exists_sign_commutator` 构造商群中的两个元素，其积分根矩阵模四可交换，但复合作用在零标签 delta 向量的平移点上分别为 −1 和 1。式 (2.6) 的精确二符号核因而确定其交换子为中心负符号。

`levelFour_kernel_le_commutator` 证明整个中心核包含于导出子群。`levelFour_extension_nonsplit` 证明商投影没有群同态右逆，使用中心扩张中任意两个提升只相差中心元素的事实。

本轮完成命题 2.3、2.4 所述固定向量、中心核包含关系和不分裂性。原文随后对二阶群上同调类及截面 cocycle 的表述尚未另建群上同调接口。验收与独立审查分别记录在 `VERIFICATION.json` 和 `REVIEW.md`。
