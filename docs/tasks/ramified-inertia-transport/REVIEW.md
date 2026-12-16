# Round 7 独立审查 · ramified-inertia-transport v3

**Verdict: PASS**

2026-12-14。九条定理覆盖原书 §6.3 式 (6.7) 的位移共轭、标签运输、惯性群判据及指数。未发现阻塞问题。独立数学审查与外部 harness 的 `VERIFIED` 分别成立。

## 范围与版本

- 对照[原书第 22 页](../../Char2Theta_monograph_68p.pdf#page=22)、第 20 页引理 6.1、第 21–22 页定理 6.5、[本轮计划](PLAN.md)、[第六轮标签定义](../../../Char2Theta/Section3/RamifiedEigenspaceLabels.lean)和[本轮源码](../../../Char2Theta/Section3/RamifiedInertiaTransport.lean)。用 Poppler 提取正文并查看第 22 页渲染，核对上下标、矩阵块和符号。
- `shasum -a 256 Char2Theta/Section3/RamifiedInertiaTransport.lean` 得到 `2cd131bdc8bb503b0d5a0cff17bdd063a3ded19cf2cc6401d1f051798dc28b6b`，与最终运行归档的同名源码一致。
- `Char2Theta.lean` 直接导入 `Char2Theta.Section3.RamifiedInertiaTransport`。审查止于式 (6.7) 及其运输论证。原书紧接着的惯性群表示延拓、障碍消失及诱导同构留给后续任务。

## 数学对象与量词

沿用有限扩张 $F/\mathbb Q_2$、整数环 $\mathcal O$、导子 $4\mathcal O$ 的 $\psi$ 和原格表示 $\tau_L$。群为 `metaplecticK`，投影为 `metaplecticIntegralProjection`。令 $g=p(\tilde g)=\left(\begin{smallmatrix}A&U\\C&D\end{smallmatrix}\right)$。第六轮给出 $m=\lfloor e/2\rfloor$、$h=e-m$、$R=\mathcal O/2\mathcal O$、$S=\mathcal O/\varpi^m\mathcal O$、$B=\varpi^hR$。$V_\ell$ 是 `LocalLatticeSpace` 中全部层位移的共同特征空间。由 `labelChar_of_lift`，$D(\varpi^h w)$ 在其上取值 $(-1)^{\lambda(\varpi^h\ell^Tw)}$。

逐项展开本轮八个公开定义及私有辅助定义（第 24–69 行）：

- `Q₀` 为 $u^Tv$。`integralD` 先模二约化，再按 `displacement` 的 $Z_uX_v$ 顺序相乘。
- `diagonals` 对每列的上下两半逐项相乘求和，先左后右，正是 $d(g)=(\operatorname{diag}(A^TC),\operatorname{diag}(U^TD))^T$。`linearPhase` 逐坐标先乘 $\delta$ 再约化、施加 $T$。`residueSquareAdjoint_spec` 给出引理 6.1 的 $\lambda(T(a)x)=\lambda(ax^2)$。
- `transposeOn` 在先 $u$ 后 $v$ 的 `symplecticBasis` 下取普通矩阵转置。`scaled` 在 $R^{2n}$ 中乘 $\overline{\varpi^h}$。更换标签提升产生的差落在 $\varpi^m\mathcal O$，缩放后因 $h+m=e$ 消失。
- `transportLabel` 对 $\tau_L(\tilde g)V_\ell$ 用 `Function.invFun V` 取标签。第 6 条证明像存在，`weights_internal` 与 `weight_ne_bot` 保证标签唯一。`subspaceStabilizer` 以子模像相等为成员条件并证明群公理，`inertiaSubgroup` 将其用于实际的 $\tau_L,V_\ell$，独立于待证坐标判据。

原书取 $e>1$。源码和新增契约均对一般分歧指数、任意秩成立，包含全部分歧正秩情形。$e=1$ 时 $m=0$，或 $n=0$ 时，标签集均为单点，指数为 1。$e>1,n>0$ 时 $m\ge1$，标签数 $q^{2nm}>1$，每个权空间非零。任意一致化元均可用，`uniformizerNonempty` 和第 1 条保证选取有据。没有把传递性、标签可解性或所求指数作为假设。

## 九条定理逐项核对

| 源码起始行与声明 | 原文对应与证明核对 |
|---|---|
| 71 · `layer_square` | $2h\ge e$ 给出 $B^2=0$ 及整数环中 $2\delta=(\varpi^h)^2$ 的解。后续对所有满足等式的 $\delta$ 量化。 |
| 92 · `mixed_vanish` | 辛配对不变使 $Q_0(gw)-Q_0(w)$ 模二的极化为零。按基列展开只剩两块对角乘坐标平方。再乘 $2\delta$ 即得原书的模四混合项消失。 |
| 142 · `phase_sign` | 在 $z=\varpi^hw$ 取 $Q_0(z)-Q_0(gz)$，提出 $2\delta$ 后才用特征二消去反号。逐项用平方伴随得到 $(-1)^{\lambda(T(\delta d(g))^Tw)}$。 |
| 181 · `displacement_conjugate` | 对任意整数向量 $z$，Heisenberg 乘法给出 $D(z)=\rho_\psi(z,Q_0(z))$。协变性及中心标量分解给出 $\tau_L(\tilde g)D(z)\tau_L(\tilde g)^{-1}=\psi(Q_0(z)-Q_0(gz))D(gz)$。 |
| 222 · `transport_iff` | 任意源、目标提升 $a,b$ 下，$\tau_L(\tilde g)V_{\bar a}=V_{\bar b}$ 当且仅当 $\varpi^h(g^Tb-a)=T(\delta d(g))$ 于 $R^{2n}$。转置作用于目标。正向用非零权向量和完美配对逐坐标分离，逆向用可逆线性映射证明成员等价及双向包含。 |
| 378 · `transport_spec` | $\delta\varpi^{2m}=0$ 于 $R$，故相位坐标零化 $\varpi^mR$，由互零化关系落在 $B$。提出 $\varpi^h$，解逆转置方程得到目标提升，确保对每个群元和标签都取到实际像。 |
| 430 · `mem_inertia_iff` | 令 $b=a$，由稳定子定义得 $\tilde g\in I_\ell\iff\varpi^h(g^T\ell-\ell)=T(\delta d(g))$，完整给出 (6.7) 左式。 |
| 436 · `transport_transitive` | 任取 $\ell,\ell'$，非零权空间的轨道和由 `tauL_isIrreducible` 等于全空间。遗漏 $\ell'$ 将违反内直和独立性及 $V_{\ell'}\ne0$，故存在实际群元把前者送至后者。 |
| 468 · `inertia_index` | 两群元运输到同一标签当且仅当其左陪集相同。用传递性、标签单射性构造陪集与标签的双射，再用 `label_count` 得 $[\widetilde K:I_\ell]=q^{2nm}$，即 (6.7) 右式。无需整个群有限。 |

## 证明、实例与总入口

逐段检查源码并检索，未见 `sorry`、`admit`、新公理、`native_decide`、`unsafe`、`implemented_by` 或实例注册。全文件处于 `noncomputable section`，私有稳定子另显式标注。`transport_iff` 第 227–231 行的五个 `letI` 均为证明内的 `inferInstance`，作用域局限于该证明。

`lake env lean --stdin` 在 `import Char2Theta` 下退出码为 0。按模块索引读取 `Lean.Meta.instanceExtension.ext.getModuleEntries` 得到 **0** 条全局或 scoped 实例。整数环对 $F$ 的 `Algebra.smul_def`、原格复标量的 `smul_add` 及显式 `MeasurableSpace`、`BorelSpace` 下的 `transport_spec` 均通过，所查标量、加法群与可测结构路径未见菱形冲突。`#print axioms` 对 `inertia_index` 返回 `propext`、`Classical.choice`、`Quot.sound`。

## 契约与冻结完整性

以项目同级 `review/` 为相对根。第六轮实际基线为 `char2theta_ramified_eigenspace_labels_v3_20261212/prove`。其 `source/harness/SourceContracts.lean` 全部 **52,791 字节、130 个 example** 是当前文件的逐字节前缀。`diff -u` 仅见末尾增加 69 行、3,072 字节，合计 **139** 个 example。第六轮标签源码也与其完整运行 `20261213-001039-26373d80` 归档一致。

新增九例依次检查显式 $ZX$ 与点积差的共轭、平方零与 $\delta$ 存在、对角平方展开、符号相位、双标签充要条件、像等式、稳定子充要条件、任意两标签可达以及显式 $e/2$ 整除指数。两条判据直接写出 `Matrix.toLin` 和矩阵转置。九例均调用相应定理，限定了实质结论。部分例子共用 `diagonals`、`linearPhase`、`scaled` 等定义，内部公式另由上述逐项核对和冻结源码保护。

`.harness/active.json` 指向 `char2theta_ramified_inertia_transport_v3_20261213/prove`。任务 JSON 与基线一致，九个目标和可编辑证明顺序相同，`freeze_headers=true`。按各自 `baseline.json` 核算第六轮 v3、第七轮初版、v2、v3 的归档文件（分别 291、294、294、294 项）及每份的 5 个可信文件，摘要均匹配。当前工作区与 v3 的 294 项比较仅本轮目标文件有差异，71 个指定保护文件均一致。将九个证明体在内存中替换回冻结占位后，整份源码逐字节相同。未发现篡改迹象，完整性判断以留存基线为准。

## 外部验收记录

在 v3 的 `prove/runs/` 中逐份核对 `progress.json`、`result.json` 和归档源码。每次 `completed` 都是任务顺序的精确前缀，`checked` 集合一致，`next` 依次向后移动，已完成部分与最终源码一致。

| 完成数 | 运行 ID | 下一条 |
|---|---|---|
| 0/9 建基线 | `20261213-142735-0db32258` | `layer_square` |
| 0/9 | `20261213-142754-757c369e` | `layer_square` |
| 1/9 | `20261213-142814-7a682a25` | `mixed_vanish` |
| 2/9 | `20261213-142831-2f120a5e` | `phase_sign` |
| 3/9 | `20261213-142945-04ed05b8` | `displacement_conjugate` |
| 4/9 | `20261213-143009-82626c14` | `transport_iff` |
| 5/9 | `20261213-145149-386b8452` | `transport_spec` |
| 6/9 | `20261214-210142-0cfde7bf` | `mem_inertia_iff` |
| 7/9 | `20261214-210505-d471ce6d` | `transport_transitive` |
| 8/9 | `20261214-224211-7c19cab1` | `inertia_index` |
| 9/9 | `20261214-230637-c9b7d2af` | 无 |

建基线为 `BASELINE_CREATED`，随后十次均为 `STAGE_PASSED`。完整运行 **`20261214-231320-2e02f53c/result.json`** 单独记录 **`VERIFIED`**、`error=null`。对应进度为 `PROOFS_CHECKED`、9/9、`next=null`。

九个事件依次为 `inspect-header-commands`、`inspect-imports`、`build`、`elaborate-headers`、`inspect-header-progress`、`inspect-environment`、`inspect-progress`、`source-semantics`、`audit`，全部 `exit_code=0`、`timed_out=false`。逐项对照日志所得：

- 静态导入清单与 34 个源码模块完全相符，最终环境覆盖全部 34 个模块及九条目标。`02-build.log` 记录构建成功，3,844 个 jobs。
- 最终 `HeaderCheckpoint.lean` 与总入口导入加冻结头完全一致。`Inspect.lean` 用 `Kernel.isDefEqGuarded` 比较真实定理类型与冻结命题，九条均非 pending。序列化类型中生成的实例证明名称存在差异，内核定义等价检查通过。`06-inspect-progress.log` 与最终进度逐项目吻合。
- `source-semantics` 以 `-DwarningAsError=true` 对外部冻结的 139 个契约执行 Lean，日志为空，回执成功。`08-audit.log` 记录遍历 3,522 个项目声明，包含私有及生成声明。核对 `Audit.lean` 的传递公理白名单严格为 `{propext, Classical.choice, Quot.sound}`，九条目标各自的公理集也均为这三项。

本次独立复核使用已记录的完整验收证据，未重跑 `bash scripts/check.sh`。

## 非阻塞观察

1. `harness/tasks/ramified-inertia-transport.json` 的 `description` 仍写 `Round 7 v2`，进度记录沿用该文字。活动路径、冻结头、实际源码和完整回执均对应 v3。建议下次建立新基线时同步说明文字，保留现有冻结材料。
2. `PLAN.md` 写明契约按 $e>1$ 取值，实际九例未加该限制，覆盖更广。计划还预期用维数证明逆向包含，实际用线性等价的逆映射直接证明；标签唯一性由内直和与非零性给出。上述差异均保留原书要求的结论。
