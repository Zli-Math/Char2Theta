# §1.3 导出群二重核：2026-10-22 核对记录

## 本轮目标与状态

目标保持为现有实际交织群 `LocalIntertwiner F n ψ hψ` 的导出子群，依次证明：

1. 若 `localIntertwinerScalar F n ψ hψ c` 属于 `localIntertwinerDerived F n ψ hψ`，则 `c ^ 2 = 1`。
2. 在 `0 < n` 下，`localIntertwinerScalar F n ψ hψ (-1)` 属于该导出子群。
3. 在 `0 < n` 下，由既有标量核定理和上述两项，得到实际导出投影的核恰为 `{1, -1}` 的标量像。

本轮没有完成这些 Lean 证明，也没有新增可验收的数学声明。所有现有 Lean 源码、
任务板、工具链、依赖、`Audit.lean` 和活动 harness 基线保持原样；没有引入额外假设、
`IsSquare (-1)` 的受限替代目标、抽象覆盖公理，或更换实际导出群。
没有提交或推送。

## 现有证据能推出什么

`Char2Theta/Section1/DyadicWeil.lean`：

- 第 2482 行 `localIntertwinerDerived` 定义为实际交织群的 `commutator`。
- 第 2959 行的 `derivedIntertwinerProjection_surjective` 给出到完整辛群的满射。
- 第 3555 行 `localIntertwinerProjection_ker_eq_scalar_range` 识别环境投影核为全部酉标量。
- 第 3568、3577 行的 `derivedIntertwinerKernel_scalar`、`derivedIntertwinerKernel_central`
  分别给出实际导出核的标量性和中心性，没有给出这些标量的阶。
- 第 1264 行 `norm_localWeilIndex` 给出模长为 1；第 2632 行
  `derivedIntertwinerWeyl_operator` 识别标准根词与 Gaussian 标量乘 Fourier 算子。
  这些结论尚不包含 Weil 指数的判别式或 Hilbert 符号公式。

中心性、投影满射及模长为 1 均不能单独确定核的阶数。`𝓕ψ⁴ = Id` 也不能直接替换为
规范 Weyl 提升的四次幂为恒等：现有提升还含有实际 Gaussian 标量。

## 两条核对路线及未完成的环节

### 从乘法特征限制导出核

一个充分的构造是给出群同态

`χ₂ : LocalIntertwiner F n ψ hψ →* unitary ℂ`

并证明 `χ₂ (localIntertwinerScalar F n ψ hψ c) = c ^ 2`。交换目标群上的任意群同态
都消去导出子群；mathlib 的 `GroupTheory/Abelianization/Defs.lean` 与
`GroupTheory/Commutator/Basic.lean` 已提供相应群论工具。因此构造出此特征后，
第一项目标的群论收尾很短。

尚未构造的是这个 `χ₂` 本身，尤其是它与交织算子乘法相容的证明。
不能将其存在性作为新假设后把所得条件性结论记为第一项目标已经完成。

### 从 Gaussian 算术构造该特征并排除分裂

[Chinello–Turchetti 原文](https://arxiv.org/pdf/1309.5181) 的 §4.3 与 §5
提供一条可继续形式化的路线：用 Weil 指数平方的判别式公式构造上面的平方特征，
再用四元数除代数范数型的 Weil 指数及秩一根关系排除分裂。
这是参考路线，并非已在本项目中证明的结论。

该路线的缺口包括：

- 与现有 `localWeilIndex` 归一化相容的二次型同构不变性、正交和乘法性及双曲型公式；
- 局部 Hilbert 符号和相应 Weil 指数平方公式；
- 辛群开 Bruhat 单元的乘法关系及平方特征的表示无关性；
- 四元数除代数范数型的 Weil 指数为 `−1`，以及用于实际交织群的不分裂证明；
- 秩一交织群到实际正秩交织群的兼容嵌入及其对中心标量的保持。

固定 mathlib 提交 `81a5d257c8e410db227a6665ed08f64fea08e997` 中已检索
`metaplectic`、`WeilIndex`、`HilbertSymbol`、`Pfister`、`WittGroup` 等名称与关键词，
并查看二次型、四元数、局部域和交换子模块，没有找到可以直接承担这些目标的定理。
此为本轮检索结果，不是对所有可能命名或证明路线的穷尽性断言。
本轮没有启动新的 LSP 证明会话，也没有进行候选 Lean 证明体的编译尝试；工作停留在
目标与依赖核对阶段。

一旦第一项成立，再证明正秩时环境中心扩张不分裂，就能完成第二项：若负恒等不在
实际导出群中，其投影核只能平凡；满射随即成为同构，逆映射与包含映射复合会给出
环境扩张的分裂，与不分裂定理矛盾。这里的不分裂仍须证明，不能当作公理使用。

## 引用版本中需另行修复的正秩归约

本次所读 arXiv:1309.5181v1 第 25 页 Theorem 5.4 中，印出的嵌入矩阵在 `n > 1` 时
第 2、4 个块行相同，因此奇异，不能属于辛群。把补空间简单改为恒等扩张虽然可修复
可逆性，却会使上右块 `β` 奇异，仍不属于该段使用的开单元 `Ω(W)`。所以这段论证
不能按印出的矩阵直接移植；需要另证秩一到正秩实际交织群的兼容嵌入，或采用经核实的
其他正秩归约。此处指出的是所引用版本的具体公式问题，不是否定不分裂结论。

## dyadic 文献勘误

作者的 [Addendum](https://iris.uniroma1.it/retrieve/e3835323-bb4b-15e8-e053-a505fe0a3de9/Chinello_Weil-representation_erratum_2015.pdf)
明确纠正原文 §4.3：剩余特征 2 时，未归一化的 Weil 指数一般只能保证是八次单位根，
不能一概使用 `γ(Q)^4 = 1`。勘误同时说明判别式平方公式和 §5 的二重覆盖结论仍然有效。

因此，不能通过假定所有 Gaussian 标量为四次单位根来消去当前缺口。文献中的指数、
判别式和加法特征仍需逐项对应到本项目的 `ψ(2 x·y)` Fourier 核和正 Haar 归一化；
此处未把文献公式直接当作 Lean 定理。

## 版本与验证边界

实际项目：`/Users/zheli/科研/AI4MATH/Char2Theta`。
`DyadicWeil.lean` SHA-256：
`ae5bd240ec84f277832ddc6ded4bde03ae019e7833c1711ed0e87e4a8c388835`。
Git HEAD：`ce6f2d755f7cf215d2549eae88d4fa5e5203cd9c`。

本轮逐一核对既有 v4 基线中的 216 个契约文件，哈希全部匹配；活动基线未替换。
上一轮完整验收的运行标识为 `20261021-174723-90aded71`。这只支持原有版本已通过验收，
不表示本轮三个新目标已通过，也不是本轮新执行的完整构建或公理审计。
由于本轮没有修改 Lean 或受保护文件，未重复运行相同完整构建。

独立审查报告另存为 `REVIEW.md`，其审查范围是本记录、相关源码和引用文献；
不能将文档审查记为尚不存在的目标证明通过。
