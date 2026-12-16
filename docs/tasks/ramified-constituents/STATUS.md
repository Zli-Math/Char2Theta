# 定理 6.5 的具名不可约分量与全项目交付

2026-12-17。Lean 4.32.0。原文见[专著第 21–22 页](../../Char2Theta_monograph_68p.pdf#page=21)，秩的约定在第 6 页。[源码](../../../Char2Theta/Section3/RamifiedConstituents.lean) · [验收摘要](VERIFICATION.json) · [独立审查](REVIEW.md)

## 数学结论

在原格空间 $S_L$ 上将 $\tau_L$ 限制到 `levelTwoInK`。对 $n\ge1$，`RamifiedLabels.weight_constituents` 给出由 $\ell\in S^{2n}$ 索引的子表示族。每个底层子空间恰为第六轮定义的 $V_\ell$，且这些子表示构成内直和、分别不可约、两两不等价。这里 $S=\mathcal O/\mathfrak m^{\lfloor e/2\rfloor}$。非分歧时退化为单一标签。

稳定性使用 `metaplecticLevelTwo_tauL_image` 与 `layer_displacement`。把一个非零向量投影到 `theorem_3_5` 的某个非零坐标，得到向不可约块的满交织映射。由 `weight_finrank`，源与目标的维数同为 $q^{n(e\bmod 2)}$，故这个映射是同构。若两个分量等价，则任一中心位移在两者上的标量相同。用 `labelChar_bijective` 的单射性得到标签相同。惯性群表示的延拓及诱导同构留作后续工作。

## 冻结与检查点

证明目录为项目同级 `review/char2theta_ramified_constituents_v2_20261217/prove`。五个正式目标同批冻结。投影、稳定性和不可约性在首次冻结后已有试编译，因 Lean 导出签名的成本重新进入形式化阶段，见[签名说明](PLAN.md)。首次快照保存在 `review/char2theta_ramified_constituents_20261217/prove`。以其原始 `headers.lean.inc` 和 `Inspect.lean` 直接检查已编译模块，内核确认五项定理类型均与原始命题定义相等。两版的原文用例相同。

| 进度 | 本步 | 运行 |
|---|---|---|
| 0/5 | 冻结五个定理头 | `20261217-035608-ff519ee2` |
| 1/5 | `irreducible_of_block_dimension` | `20261217-035654-ab77210a` |
| 2/5 | `weight_stable` | `20261217-035723-945add7a` |
| 3/5 | `weight_irreducible` | `20261217-035802-44758c5e` |
| 4/5 | `weights_inequivalent` | `20261217-040039-c087dcb4` |
| 5/5 | `weight_constituents` | `20261217-040153-2b1bf252` |

证明阶段完整验收 `20261217-040250-7d1773ab` 返回 **VERIFIED**。五个目标全部通过。原始 139 条契约的 55,863 字节完整保留，追加四条调用原始子表示接口的用例。公理审计遍历 3,551 个声明。

## 精简和交付

- 二次域模块复用 mathlib 的 `QuadraticAlgebra.omega_mul_omega_eq_mk`，模二、模四约化共用一个整数坐标同态。Clifford 模块把两段系数保持证明合并为对任意域宇宙成立的私有引理，单独处理高斯有理数域中的有限阶标量。两个模块合计缩短 115 行。
- [全项目清单](../../../harness/tasks/global-review.json)保留 1,552 项旧目标，补列七个模块的 58 个定理和 40 个定义或缩写，增加本轮五个定理与五个透明缩写。旧 1,650 项在精简前后的名称、模块、种类和序列化类型逐项一致。[当前覆盖表](../global-review/COVERAGE.md)采用 34 个数学模块的统计。路线图中的 26 个模块和按任务估算的数量沿用扩展前的计划口径。
- [任务表](../../../harness/tasks.json)的 50 项任务均能解析依赖且无环。现有 `python3 -B -m unittest discover -s tests -p test_harness.py -v` 共 22 项通过。
- 最终 `integrity` 基线为项目同级 `review/char2theta_ramified_constituents_v2_20261217/delivery-final`。初始化运行 `20261217-040937-ebf1bb97`，保护 320 项输入，不开放证明体编辑。通过 `bash scripts/check.sh --timeout 1800` 取得完整回执 `20261217-041246-b228c3f5`，状态 **VERIFIED**。静态覆盖 35 个模块（含总入口），构建及 1,660 项环境核对、143 条原文用例均通过。构建保留四个旧模块的 14 条既有警告。审计 3,569 个声明，允许的公理仅为 `propext`、`Classical.choice`、`Quot.sound`。

## 在新检出目录复验

外部冻结目录与本机活动指针不纳入 Git。取得锁定依赖后，在项目根目录用一个尚未存在的项目外路径创建本机基线，再调用完整入口。

```sh
python3 scripts/harness.py init --task harness/tasks/global-review.json \
  --state ../review/char2theta-local-delivery --activate --timeout 1800
bash scripts/check.sh --timeout 1800
```

新建基线可以复验检出版本。核对历史冻结过程时须使用相应原始快照。
