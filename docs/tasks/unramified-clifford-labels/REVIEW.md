# §7.2 非分歧 Weil 像的 Clifford 标签与真包含独立审查

**2026-12-11 独立审查通过（PASS）。** 一个定义和八个定理均与计划及原文相符。对正秩非分歧扩张，实际 Weil 矩阵在同一组 Pauli 坐标中属于标准有限群 $G_{nf}$。当 $f>1$ 时，该包含严格，酉正规化群及其射影商中的像也都是真子群。发现两处低严重度的维护问题。

## 版本与范围

| 核验对象 | 版本或标识 |
|---|---|
| 工具链 | Lean 4.32.0，提交 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`。Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997` |
| 交付源码 | `Char2Theta/Section4/UnramifiedCliffordLabels.lean`，SHA-256 `3c57c69d337b9007235b3f827a783eff04bd3a93c09973eaa8fdefd6d0764492` |
| 专著 | 68 页本第 6、20–23 页，SHA-256 `4acd884e7c9fda1a62edca03072c181ec03fd405f2983efc0eb66a0f80045a10`。另对照旧版 §4.1.1、§4.2 |
| 冻结与验收 | `prove/baseline.json` 的 SHA-256 为 `2dce5847edb9d027a42bd7dafaf5a7643134d6b28d04b22f21a1eda0f5e37736`。最终运行 `20261211-211640-95c529aa`，状态 `VERIFIED` |

## 数学与证明

第 6 页式 (1.2) 固定导子理想，第 20 页式 (6.2) 固定平移、调制和二元配对，第 21 页定理 6.3 给出约化正合列与标量中心。第 22 页 §7.1 区分有限群、酉正规化群及其射影商。第 23 页 §7.2 首段在 $e=1$ 时以 $R=k$ 比较它们的标签作用。逐项核对计划中的定义体、八个定理头和最终环境中的参数，均相符。[专著](../../Char2Theta_monograph_68p.pdf#page=23) · [计划](PLAN.md) · [交付源码](../../../Char2Theta/Section4/UnramifiedCliffordLabels.lean)

| 定义或定理（源码行） | 核验结果 |
|---|---|
| `cliffordEmbedding`、① `cliffordEmbedding_spec`（24、30） | 从 `clifford_inclusion` 选择同一个群同态。其定义域是格 Weil 算子像，规格同时给出单射、有限像以及每个元素在所选坐标下的矩阵等式。 |
| ② `projectiveSymplectic_cliffordEmbedding`（35） | 将实际算子提升到 `tauL`，用 Heisenberg 协变性、`pauli_matrix` 和 Pauli 矩阵的忠实性识别共轭。取任意标签的 Pauli 代表，经 $R\simeq k$ 运输，得到同一个算子的二元辛作用等于其剩余域约化的作用。 |
| ③ `cliffordEmbedding_label_range`（103） | 正向用逐点交换式，反向用 `pauli_exact` 的约化满射性，得到两个标签像相等。 |
| ④ `mem_residue_label_range_iff`（117） | 将二元辛作用搬回 $W(k)$。与所有 $k$ 标量可交换给出 $k$ 线性。对每个 $av,w$ 使用二元配对恒等式，再以 `binaryCharacter_annihilator` 恢复 $k$ 值配对，构造出所需的剩余域辛矩阵。 |
| ⑤ `exists_clifford_lift_outside_weil`（167） | 对指定的像外标签，两次满射提升得到算子 $U$。交换式排除其射影类落在 Weil 像，进而排除 $U$ 本身。 |
| ⑥ `cliffordEmbedding_ranges_lt_top`（182） | $f>1$ 和正秩保证存在兼容嵌入与像外标签。第五项给出的同一对 $U,[U]$ 分别见证两个真包含。 |
| ⑦ `weilMatrix_mem_q2_range`（190） | 给出每个源矩阵在标准有限 Weil 群中的精确原像。该项对所有 $f$ 成立，标量处理见下段。 |
| ⑧ `cliffordEmbedding_range_lt_q2`（586） | 由第七项和 $b$ 的逐矩阵规格得到包含。将第五项的像外算子写成标量乘 $b(z)$，两者有同一射影类，故有限群中的 $b(z)$ 见证严格性。`Q2.exists_clifford_inclusion` 提供满足规格的单射 $b$，新增契约实际取用了它。 |

**第七项的标量。** 两边的 `weilMatrix` 都在以 `Bits Q` 为指标的标准 Pauli 空间中取矩阵。先由 `Q2.clifford_eq_scalar_mul` 得 $M=cN$，其中 $N$ 来自标准有限 Weil 群。整根生成元保持 $\mathbf Q(i)$ 值格函数。负根的 Fourier 共轭中两个归一化因子的乘积等于标签数的倒数。分别对两边的指标基向量应用这一性质，得到 $M,N$ 的矩阵元均在 $\mathbf Q(i)$。取 $N$ 的非零矩阵元作商便得 $c\in\mathbf Q(i)$。两群阶 $a,b$ 均为正，由 $M^a=N^b=1$ 得 $c^{ab}=1$。对 $c$ 和 $-ic$ 取迹，得 $2\Re c,2\Im c$ 均为整数。两者的平方和为 4，故 $c\in\{1,-1,i,-i\}$。最后用 `Q2.center_eq_mu4` 取出中心元 $z$，以乘积 $zq$ 实现 **$W(zq)=M$**（第 562–584 行）。

**字符归一化。** 第七、八项的 `hi` 只约束比较侧的 $\mathbf Q_2$ 字符。第 22 页 §7.1 式 (7.2) 与旧版 §4.1.1 均取 $\psi_0(1)=i$，第 23 页式 (8.1) 也采用这一约定。第七项实际使用 `hi` 识别 $\mathbf Q(\psi_0(1))=\mathbf Q(i)$。源域的 $\psi$ 始终只须满足原文导子条件。[新版 §7.1](../../Char2Theta_monograph_68p.pdf#page=22) · [旧版 §4](../../Char2Theta.pdf)

## 冻结与顺序检查点

每个有效的 `progress.json` 都按冻结顺序记录已完成前缀和下一目标。取交付源码的已完成证明及冻结源码的待证部分重建各步文件，19 份均与该次运行保存的源码逐字节相等。下表为首次达到对应进度的运行，日期前缀均为 `20261211-`。

| 进度 | 运行 | 进度 | 运行 | 进度 | 运行 |
|---|---|---|---|---|---|
| 0/8 | `153551-822eae11` | 3/8 | `154404-cea20301` | 6/8 | `154957-3d47d7f0` |
| 1/8 | `153916-4c6ecff2` | 4/8 | `154447-e3cba3fd` | 7/8 | `210553-847dbc20` |
| 2/8 | `154156-e8f6e695` | 5/8 | `154713-6844d161` | 8/8 | `210843-710f2e8b` |

`210639-1b6be332` 的定理头展开达到心跳上限，留下 `UNAVAILABLE`。另有六个运行目录没有最终回执。随后首次 8/8 与完整验收均成功。最终 `progress.json` 与顶层副本相同，状态为 `PROOFS_CHECKED`，`next` 为空。分别对工作区、首次 8/8 和最终验收留存的源码执行 `shasum -a 256`，三者均得到上表所列交付哈希。最终 JSON 未单列该哈希。冻结清单记录的是初始占位源码哈希，按日志中的八个证明区间重算的骨架哈希与冻结值吻合。

## 契约与公理

- **声明保护。** 任务清单与冻结副本一致，八个目标只开放相应证明体。279 个冻结条目中，其余 278 个工作区文件逐字节匹配，包括清单列出的全部 61 个保护文件。`lean-toolchain`、`lakefile.toml`、`lake-manifest.json`、`Audit.lean`、`docs/Char2Theta.pdf` 还与上一轮快照和 Git HEAD 一致。
- **既有快照。** 上一轮基线哈希与其已交付报告一致，其 276 个冻结条目及 5 个可信文件全部匹配。对更广的历史目录，146 份附有源码的旧基线共复算 33,540 个源文件及可信文件条目，全部匹配。其余 3 份旧基线没有源码树。43 个旧任务目录中，未发现本轮冻结后修改的文件。
- **源码契约。** 上一轮 `SourceContracts.lean` 的完整 35,288 字节是当前文件的精确前缀，SHA-256 为 `7e21c85907c326b70ff9c693e687fde1047645e28ee673f9eddd7682f065efcc`。原 82 个 `example` 之后仅追加本任务的 6 个，共 88 个。新增用例从总入口取实际矩阵、同一个标签嵌入、指定提升、两种正规化群真包含、有限矩阵原像及有限群真包含。当前契约全文与本轮冻结副本相同。[源码契约](../../../harness/SourceContracts.lean)
- **完整回执。** `Char2Theta.lean` 直接导入任务模块。从 `01-inspect-imports.log` 重建导入图可达 29/29 个项目模块，均出现在 `05-inspect-environment.log` 中，八个目标均归属交付模块。`result.json` 的九个外部命令全部退出 0。构建完成 3,835 个作业，警告来自四个既有模块。冻结契约以 `-DwarningAsError=true` 通过，`07-source-semantics.log` 为空。`08-audit.log` 记录 3,174 个声明通过公理审计。[最终回执](../../../../review/char2theta_unramified_clifford_labels_20261211/prove/runs/20261211-211640-95c529aa/result.json)
- **独立 Lean 核验。** `lean -DwarningAsError=true Char2Theta/Section4/UnramifiedCliffordLabels.lean` 退出 0。从总入口逐一执行 `#print axioms`，八项均恰有 `propext`、`Classical.choice`、`Quot.sound`。独立执行冻结的 `Audit.lean` 同样通过 3,174 个声明。交付模块搜索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by` 均为零命中。项目级构建和 88 项契约重放采用上述完整运行回执。

## 问题与未核事项

- **低 · 证明维护。** 交付模块第 211 行的 `entriesF` 与第 314 行的 `entriesQ` 重复同一段约百行的整根与 Fourier 论证。后者对任意域、秩和导子字符量化，足以分别实例化到 $F$ 和 $\mathbf Q_2$。两份证明都通过内核检查，重复会增加今后修改这段论证的成本。
- **低 · 既有文档。** `harness/SourceContracts.lean:3` 的文件总说明仍仅列旧版第 2–10 页。第 667 行已为本轮用例准确标注新版第 22–23 页。

数学结论、冻结签名和本轮完整验收均通过。旧快照的内容完整性以留存清单为核对边界。
