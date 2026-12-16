# 式 (2.6) 的 cocycle 与复系数 H²

已构造 `levelFourCocycle : G → G → μ₂`，其中 G 为原 `Sp₂ₙ(𝒪/4𝒪)`。`levelFourCocycle_spec` 识别它为实际扩张截面的乘法缺陷；归一化和 2-cocycle 恒等式分别由 `levelFourCocycle_normalized` 与 `levelFourCocycle_identity` 给出。

`levelFourComplexCocycle` 经通常的 μ₂→ℂˣ 嵌入得到 mathlib 的二余循环，`levelFourCohomologyClass` 为其实际 `H2π` 像。`levelFourCohomologyClass_eq_section` 证明任意集合截面产生同一类。`levelFourCohomologyClass_ne_zero` 证明该复系数类非零，覆盖原文第二章末段；不以 μ₂ 扩张不分裂代替复系数非零性。

原域、导子及正秩约定保持不变。构造使用经典选择，不声称给出了可执行截面或计算 cocycle 的显式算法。本轮仅补全这一末段，不另作全篇覆盖审计。机械验证与独立审查分别见 `VERIFICATION.json` 和 `REVIEW.md`；没有提交或推送。
