# 第二章规范根提升

来源为原文第 4 页式 (2.2) 和 [Takeda–Wood §1.3](https://arxiv.org/html/1506.05445#S1.SS3)。
新模块 `Char2Theta/Section2/CanonicalRoots.lean` 从第一章原实际群与表示出发，保留原符号。

## 数学范围

- `metaplectic_additive_lift_unique`：中心二阶核与 F 的可二除性给出同投影加法提升唯一性；不增加连续性假设。
- `canonicalDifferenceRoot`、`canonicalShortRoot`、`canonicalLongRoot`：原实际导出群中的同态，及式 (2.2)、标准辛矩阵和全 L² 算子相容性。
- 差根由坐标伸缩交换子构造；`rootShearLinear_scale` 给出精确 Haar 因子 1。
- `integralCanonical*Root` 及 `tauL_canonical*Root`：积分提升在原紧开子群中的成员资格和实际格表示限制。
- `canonicalNegativeQuadraticRoot`：负参数 Fourier 共轭、正的左下矩阵块、与实际 Weyl 根词共轭的相等性。
- `omegaPsi_canonicalWeyl`：保留既有 Gaussian 积分定义的 Weil 标量。

以上沿用原局部域、导子条件和测度实例。对差根及和根使用原必要条件 `i ≠ j`；不增加新的存在性、核结论或算子关系假设。
数学库复用包括 `LinearEquiv.piCongrRight`、`QuadraticMap.proj`、`Commute.mul_pow`、
`Subgroup.commutator_mem_commutator`、`Matrix.transvection`、`Matrix.toBilin'` 与原项目 Fourier／Weil 定理。

## 界限

37 项目标不是第二章全章完成证明。参数的模 4／模 2 下降、负根积分专门接口、积分根生成性、
不可约性、深同余分裂与后续商群仍在 backlog；本轮没有证明一般未归一化 Weil 指数阶数。

## 核验

构建、陈述保护、覆盖和公理审计的具体结果见 `VERIFICATION.json`；独立审查见 `REVIEW.md`。
基线与原始运行日志保存在外部任务目录，不以此状态文字代替验收输出。
未提交或推送；保留本轮开始时已有的第一章工作区改动。
