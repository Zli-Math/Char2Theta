# §2.2 的模四分裂与有限商

本次证明集中在 `Section2/LevelFour.lean`。原整数环、有限商环及格表示沿用第一章和上一轮的实现。

`levelFour_unique_trivial_lift` 是命题 2.2。对模四相同的积分辛矩阵 (g,h)，其矩阵条目成对给出 `RingHom.pullback` 上的辛矩阵。对称剪切与 Weyl 矩阵生成该局部环上的辛群。长根在模四相同的参数上有相同的格作用，短根使用模二下降，而 Weyl 元素沿用同一个实际提升。因此 (g,h) 有格作用相同的提升。取 (h=1) 并相除即可构造作用平凡的提升。原二符号核与 `tauL_genuine` 给出唯一性。这里的满射 `local_symplecticMap_surjective` 也适用于有零因子的模四商。

`levelFourSharp` 定义为表示核与深同余原像的交，并有正规性实例。`levelFourSharpEquiv` 与 `levelFourSection` 给出投影同构及其逆截面。`levelFourSharpEquiv_continuous` 证明两个方向都连续，使用第一章的紧性以及离散测试向量轨道的局部常值性。

`equation_2_6` 使用 `rootsOfUnity 2 ℂ`、实际商 `levelFourExtension` 及整个 `K (A (Integers F)) n`，按 mathlib 的 `Function.MulExact` 表达中间正合性。`levelFourCentralSign_central` 和 `levelFourExtension_finite` 分别给出中心性及有限性。`levelFourTau_mk`、`levelFourTau_genuine`、`levelFourTau_isIrreducible` 验证商表示的原作用、真正性和不可约性。

冻结契约与完整核验见 `VERIFICATION.json`，独立审查见 `REVIEW.md`。命题 2.3 的固定向量和命题 2.4 的有限扩张不分裂留待后续任务。
