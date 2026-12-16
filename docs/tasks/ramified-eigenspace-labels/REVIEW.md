# ramified-eigenspace-labels · v3 独立审查

**裁决：PASS。** 四个缩写、六个定义和八个定理符合专著 §6.3 第 21–22 页及冻结计划。每个标签给出原格空间上的共同特征子空间，维数为 $q^{n(e\bmod 2)}$，这些子空间的自然求和映射是双射。按严重性统计，严重、主要、次要问题均为 0。

审查对象为工作区 [RamifiedEigenspaceLabels.lean](../../../Char2Theta/Section3/RamifiedEigenspaceLabels.lean)。工作区、首次完成 8/8 的运行及最终验证运行所保存的源码具有相同的 SHA-256：

```text
0dc0258c50835894004ab4f0953efc504e06f575769fda22ee034bab18fef1e5
```

## 数学核对

第 21 页定理 6.5 取 $J=\varpi^mR$，第 22 页用 $D(u,v)=Z_uX_v$ 给分量编号。源码的四个缩写分别给出 $m=\lfloor e/2\rfloor$、$h=e-m$、$S=\mathcal O/\mathfrak m^m$、$B=\varpi^hR$。最后一个等式由 `residueIdealLayer_uniformizer` 识别，故定义与均匀化元的选择无关。[专著第 21–22 页](../../Char2Theta_monograph_68p.pdf#page=21) · [PLAN.md](PLAN.md) · [理想层的定义](../../../Char2Theta/Section3/Heisenberg.lean)

`displacement` 在原格空间上取 $Z_uX_v$，`layerCoordinates` 将两组 $B$ 坐标依序嵌入 $R$。`liftLabel` 选取整数代表后模二约化，`labelChar` 将两个同序坐标的 Fourier 特征相乘。`weightSpace` 对全部中心位移取特征空间的交，`V` 将具体标签的特征代入这个交。公开公式对每个整数提升成立，故选择代表不改变特征或子空间。

| 定理 | 独立核对结果 |
|---|---|
| `mutual_annihilators` | 分别在深度 $h,m$ 应用理想层零化公式，得到二元配对下 $B^\perp=J$ 和 $J^\perp=B$ 两个方向的充要条件。 |
| `layer_displacement` | $B\subseteq J$ 与正交性消去交换相位，Pauli 正规形给出单射。位移把加法变为乘法，像包含纯 $Z$、纯 $X$ 的生成元，属于 $P_J$ 且与其中每个元素交换。 |
| `labelChar_of_lift` | 两个提升之差约化后属于 $J$，与 $B$ 配对为零。在 $z=\varpi^h w$ 处得到原文的 $(-1)^{\lambda(\varpi^h\ell^T w)}$，第一组坐标配 $Z$，第二组配 $X$。 |
| `label_count` | 从 $\lvert S\rvert=q^m$ 和两组各 $n$ 个坐标得到 $\lvert S^{2n}\rvert=q^{2nm}$。 |
| `labelChar_bijective` | 在两个坐标组上分别用单坐标位移区分标签，再由有限特征对偶的基数得到满射。覆盖对象是 $B^{2n}$ 上的全部复加性特征。 |
| `weight_finrank` | 在有限格模型中，调制条件把支集限制在 $a+J^n$，平移条件决定每个 $B^n$ 陪集上的值。在代表点取值并按特征相位延拓，构成与 $(J/B)^n\to\mathbb C$ 的线性同构。因此每块维数为 $q^{n(h-m)}=q^{n(e\bmod 2)}$，偶数 $e$ 时为 1，奇数时为 $q^n$。 |
| `weight_ne_bot` | 每个标签的维数均为正，因此每个特征都实际出现。 |
| `weights_internal` | 特征正交性给出各子空间的独立性。维数总和为 $q^{2nm}q^{n(h-m)}=q^{en}$，等于原格空间维数。结论是自然映射 `⨁ l, V F n ψ hψ l → LocalLatticeSpace F n` 双射，每个原格向量都有唯一分解。 |

八个定理沿用给定二进局部域及导子四的特征，定理头与计划相符。正秩时，已有 `theorem_3_5` 在其可测结构假设下给出同一限制表示的无重数不可约分解。这里中心性使每个具名子空间稳定，块数与非零块的维数均与定理 6.5 一致。标号、维数与内直和本身也覆盖 $n=0$ 及 $e=1$。[既有不可约分解](../../../Char2Theta/Section3/Restriction.lean)

## 契约、实例与来源

- 第 5 轮的 `SourceContracts.lean` 全部 **49,275 字节、120 个例子**逐字节构成现文件的前缀。追加的 3,516 字节属于 `RamifiedEigenspaceLabelsSource`，含 10 个新例子，共 130 个。新例子核对了任意均匀化元下的同序点积、纯 $Z$、纯 $X$ 位移、原格向量的特征方程、奇偶维数和内直和。[第 5 轮原件](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/source/harness/SourceContracts.lean) · [当前契约](../../../harness/SourceContracts.lean)
- [任务清单](../../../harness/tasks/ramified-eigenspace-labels.json)与 v3 冻结配置一致。工作区 69/69 个显式保护文件、290/290 个不可编辑清单条目均匹配。快照源副本 291/291 项、可信文件 5/5 项均匹配清单。唯一可编辑模块在各次运行中去除八个授权证明体后的 SHA-256 始终为 `d7dec323ae750b2cdb2579b17fe6b9b96949a6a69f2647586a88ab671da9ab3f`。冻结前的定理头与定义同计划代码块一致，比较时忽略注释与空白。[v3 冻结清单](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/baseline.json)
- `lean-toolchain`、`lakefile.toml`、`lake-manifest.json`、`Audit.lean` 及两份原文 PDF 也与第 5 轮副本逐字节一致。对 52 个先前归档目录进行了只读检查。153 份既有清单的 35,045 项源码哈希和 522 项可信文件哈希均相符。旧归档中检查的文件未见 v3 初始化以来的修改时间。第 6 轮 v2 目录保留的是未生成基线及最终回执的历史运行。
- 从 [总入口](../../../Char2Theta.lean)实际导入，`Meta.instanceExtension.ext.getModuleEntries` 返回目标模块的全局及 scoped 实例合计 **0**。与第 5 轮最终环境相比，唯一新增的导入模块是本模块。证明中的 `letI`、`haveI` 均为局部。根入口下用原假设调用奇偶维数与内直和均通过，未发现本轮引入的实例冲突。

## 运行与验证

已逐份读取 v3 的 11 份 `progress.json`。按时间顺序，基线为 0/8，专门的进度检查依次为 **0/8、1/8、2/8、3/8、4/8、5/8、6/8、7/8、8/8**，其后是最终验证的 8/8。每一步的已完成列表、待证目标与任务顺序相符。比较相邻保存源码，八次递增各自仅改变当步定理的证明体。首次 8/8 为 `20261213-000923-2594df9d`，最终运行为 `20261213-001039-26373d80`。[逐次运行目录](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs)

最终回执为 **VERIFIED**，所列 9 个子进程全部退出 0，超时 0。静态导入图与最终环境均覆盖 33/33 个交付模块，冻结定理头经内核转换核对 8/8，最终环境中八项目标均为指定模块的 theorem。`lake build` 成功完成 3,843 项作业，日志中的既有警告来自四个其他模块。原文契约启用警告即错误，退出 0。公理审计覆盖 **3,457** 个项目声明，包括私有和自动生成声明，依赖限于 `propext`、`Classical.choice`、`Quot.sound`。目标源码中 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by` 命中数均为 0。[最终回执](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-001039-26373d80/result.json) · [进度与公理依赖](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-001039-26373d80/progress.json) · [公理审计日志](../../../../review/char2theta_ramified_eigenspace_labels_v3_20261212/prove/runs/20261213-001039-26373d80/08-audit.log)

本次独立实测执行了 `shasum -a 256`、`lake env lean -DwarningAsError=true Char2Theta/Section3/RamifiedEigenspaceLabels.lean`，以及从标准输入运行的根入口实例与定理调用探针。单文件编译无诊断，两个 Lean 进程均退出 0。完整 harness 的结果取自上述冻结运行，本次未重跑。
