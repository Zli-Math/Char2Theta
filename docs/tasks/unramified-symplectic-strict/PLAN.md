# §7.2 非分歧剩余域辛群的严格嵌入

任务 ID 为 `unramified-symplectic-strict`。新模块为 `Char2Theta/Section4/UnramifiedSymplecticStrict.lean`，直接导入 `Char2Theta.Section4.FiniteImages`。这里的目录名延续旧版第四章，数学目标取自 68 页版第 23 页 §7.2 第一段。交付一个单射群同态，其像是真子群，并在原格模型的 Pauli 坐标中说明每个矩阵的作用。

## 原文与断点

- 第 6 页 §1.3 和式 (1.2) 固定有限扩张 $F/\mathbf Q_2$、$n\ge1$、$d=ef$、$q=2^f$ 及导子理想为 $4\mathcal O$ 的加法特征 $\psi$。第 23 页本段取 $e=1$、$f>1$。此时 $R=\mathcal O/2\mathcal O\simeq k$，$A=\mathcal O/4\mathcal O\simeq W_2(k)$。Lean 使用 `HasConductorFour`，其量化条件是 $\psi(a\mathcal O)=1$。
- 第 20 页 §6.1 式 (6.1)–(6.2) 给出 $P_{\rm full}$、$\psi(2a)=(-1)^{\lambda(\bar a)}$ 及 $Z_aX_b=(-1)^{\lambda(a\cdot b)}X_b Z_a$。在 $W(k)=k^n\times k^n$，辛配对为 $x\cdot y'-x'\cdot y$。项目将格标签 $(u,v)$ 写成标准 Pauli 的平移坐标 $v$ 和对偶调制坐标 $u$，次序由 `fullPauliToPauli_label` 决定。
- 第 23 页 §7.2 第一段的无编号短正合列为 $1\to P_{nf}\to G_{F,n}\to\operatorname{Sp}_{2n}(k)\to1$。现有 `Unramified.pauli_exact` 已给出该列，`pauli_matrix` 给出原格上的 Pauli 矩阵，`clifford_inclusion` 给出满足实际 `weilMatrix` 等式的有限像单射。首轮证明括号内的 $\operatorname{Sp}_{2n}(k)\subsetneq\operatorname{Sp}_{2nf}(\mathbf F_2)$。接续任务 `unramified-clifford-labels` 将同一嵌入与实际 Weil 算子的共轭逐标签对齐，推出 §7.2 的 Clifford 结论。[68 页源本](../../Char2Theta_monograph_68p.pdf)

## 为什么先选 A 的非分歧分支

本分支直接复用 `coordinates`、`unramifiedREquivResidue` 和已有的有限域辛群阶数公式。候选 A 的分歧分支还要给 $\varpi^2=2$ 的整数环建立 $R\simeq\mathbf F_2[\epsilon]/(\epsilon^2)$，按 $(\delta_0,\delta_\varpi,\delta_1,\delta_{1+\varpi})$ 固定基并证明 $D_1,D_\varpi,H$ 及 Weyl 相位，再由算子得出 $P_J\simeq(C_2)^3$ 和三行比较表。候选 B 的第 22 页式 (6.7) 涉及 $m=\lfloor e/2\rfloor$、$h=e-m$、二次修正 $T(\delta d(g))$、全 $\widetilde K$ 对具体 $V_\ell$ 的作用、轨道和诱导表示。这需要在 `Section3.Restriction` 的限制分解上另建作用与稳定子接口。两个分支各有自己的源公式和验收条件。

## 冻结的定义与六个定理头

前两项定义在同一新模块中，先于六个证明体冻结。`residueLabelCoordinates` 使用与 `Unramified.coordinates` 相同的 $d n=n f$ 搬运。`ActsOnResidueLabels` 指定候选同态在所有实际标签上的值。下方代码前半给出完整定义，后半列出首轮六个声明的准确头部；建立新快照时在每个头部后加上 harness 所要求的初始证明体 `:= by done`。


```lean
import Char2Theta.Section4.FiniteImages

set_option autoImplicit false
noncomputable section
namespace Char2Theta.Dyadic.Unramified
open scoped Char2Theta.Dyadic.BorelTopology

variable (F : Type*) [NormedField F] [NormedAlgebra ℚ_[2] F]
  [FiniteDimensional ℚ_[2] F] (n : ℕ) (ψ : AddChar F ℂˣ)
  (hψ : HasConductorFour (Integers F).toSubring ψ)
  (he : ramificationIndex (Integers F) = 1)
local notation "Q" => n * residueDegree F
local notation "k" => Residue F

def residueLabelCoordinates : W k n ≃ₗ[F₂] Labels Q := by
  let e := (unramifiedREquivResidue F he).symm
  let l : k ≃ₗ[F₂] R (Integers F) :=
    LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap 2) e.bijective
  let t := LinearEquiv.piCongrRight (fun _ : Fin n ↦ l)
  have dimEq : degree F * n = Q := by
    rw [degree_eq_ramificationIndex_mul_residueDegree, he, one_mul, Nat.mul_comm]
  exact dimEq ▸ ((LinearEquiv.prodComm F₂ (Fin n → k) (Fin n → k)).trans
    ((t.trans (pauliCoordinates F n)).prodCongr (t.trans (pauliDualCoordinates F ψ hψ n))))

local notation "C" => residueLabelCoordinates F n ψ hψ he

def ActsOnResidueLabels (ι : K k n →* K F₂ Q) : Prop :=
  ∀ (g : K k n) (v : W k n),
    symplecticAction F₂ Q (ι g) (C v) = C (symplecticAction k n g v)

theorem residueLabelCoordinates_pauli (x : FullPauli F n ψ hψ) :
    let v := (fullPauliLabel F n ψ hψ x).toAdd
    let e := unramifiedREquivResidue F he
    ((coordinates F n ψ hψ he).1 x).label =
      C (fun i ↦ e (v.1 i), fun i ↦ e (v.2 i))

theorem residueLabelCoordinates_pairing (v w : W k n) :
    binarySymplectic (C v) (C w) =
      binaryCharacter F ψ hψ ((unramifiedREquivResidue F he).symm (pairing v w))

theorem exists_residue_symplectic_lift :
    ∃ ι : K k n →* K F₂ Q, ActsOnResidueLabels F n ψ hψ he ι

theorem residue_symplectic_lift_injective (ι : K k n →* K F₂ Q)
    (hι : ActsOnResidueLabels F n ψ hψ he ι) :
    Function.Injective ι

theorem residue_symplectic_card_lt (hn : 0 < n) (hf : 1 < residueDegree F) :
    Nat.card (K k n) < Nat.card (K F₂ Q)

theorem residue_symplectic_strict (hn : 0 < n) (hf : 1 < residueDegree F) :
    ∃ ι : K k n →* K F₂ Q, ActsOnResidueLabels F n ψ hψ he ι ∧
      Function.Injective ι ∧ ι.range < ⊤

end Char2Theta.Dyadic.Unramified
```

## 证明与验收依据

| 目标 | 在锁定环境中的证明路径与验收内容 |
|---|---|
| 1. Pauli 标签 | 在 `coordinates` 中消去 $dn=nf$ 的搬运，使用 `fullPauliToPauli_label` 和 $R\simeq k$ 的往返恒等式。公式覆盖每个 `FullPauli` 元素。 |
| 2. 二元辛配对 | 两次使用 `pauliCoordinates_pairing`，再用特征二、点积交换律和 `binaryCharacter` 的线性展开配对。右端保留原 $\psi$ 产生的 $\lambda$，可处理任意满足 (1.2) 的字符。 |
| 3. 辛提升 | 共轭 $k$ 线性作用 $C\circ g\circ C^{-1}$，用 `LinearMap.restrictScalars`（或将加法同态提升为 `toZModLinearMap 2`）取得二元线性映射。`symplecticAction_preserves_pairing` 和目标 2 给出配对恒等式。`preserves_iff_matrix`、`labelSymplecticMatrixEquiv` 或 `preserves_pairing_iff_matrix` 将其送到项目实际矩阵群。用 `symplecticAction_matrix`、基表示及逐点相等验证群乘和作用相容。 |
| 4. 单射 | 用兼容等式和 $C$ 的单射消去搬运，从相同的 $k$ 线性作用取 `symplecticAction_matrix` 恢复原矩阵。 |
| 5. 严格阶数 | 第 21 页推论 6.4 式 (6.5) 的有限域因子在 `symplectic_card_finite_field` 中。代入 `residueCard_eq_two_pow` 后，源奇数因子 $2^{2fi}-1$ 对应目标中指标 $fi$，$1\le i\le n$。剩余因子均 $\ge1$，且 $fn^2<(fn)^2$。可用 `Finset.prod_le_prod_of_subset_of_one_le` 比较两个有限积。在 $n=1,f=2$ 时分别为 $60$、$720$。此计数也适用于分歧情形的剩余域，故该单项的类型无需 $e=1$。 |
| 6. 严格包含 | 对目标 3 给出的同态使用目标 4 和 5。若像为全群，有限群双射将迫使阶数相等。合同同时保留指定的矩阵作用和 `ι.range < ⊤`。 |

本轮已在项目目录用 `lake env lean -DwarningAsError=true` 检查临时文件。该文件包含上面的两个定义及 harness 形式的六个独立命题定义，沿用 checker 的局部 `linter.unusedVariables false` 来处理命题定义中的假设绑定器。Lean 4.32.0、Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997` 下退出码 0。此结果覆盖新接口的类型、实例解析、导入及定义体。六个定理证明在 Phase 2 交付。

## Phase 2 接入与执行

1. 在上述路径建立单个模块，在 `Char2Theta.lean` 增加其 import。从总入口编写 `harness/SourceContracts.lean` 的新用例。用例从 `residue_symplectic_strict` 取出具体 $\iota$，对任意 $g,v$ 展开 `ActsOnResidueLabels` 核对作用等式，并分别取单射和真子群结论；调用第一、二项目标，以原 $\psi$ 和指定标签顺序核对坐标、配对。保留现有原文用例。
2. 在 `harness/tasks.json` 登记此 ID，依赖 `chapter4-finite-images`。新增 `harness/tasks/unramified-symplectic-strict.json`，使用 `char2theta-task/v1`、`mode: prove` 和原项目根布局。六个 `targets` 依照上方顺序，完整名均以前缀 `Char2Theta.Dyadic.Unramified.` 开始，`module` 均为 `Char2Theta.Section4.UnramifiedSymplecticStrict`。`editable_proofs` 顺序相同，列出新文件和六个短声明名。沿用已审完整性规则，并在 `protected_files` 明列新版 PDF、此计划、任务索引和新任务清单。检查器自动保护旧源本、原文契约和工具链。
3. 复核源页、定义、类型和原文用例后，在项目根目录为本任务创建**全新**的外部状态目录。例中 `mktemp` 只创建父目录，`prove` 由 harness 首次创建。成功后才切换活动指针。冻结器先编译直接导入和独立命题头，完整语义用例在全部证明完成后重放。

```sh
task_parent=$(mktemp -d /Users/zheli/科研/AI4MATH/review/char2theta_unramified_symplectic_strict_XXXXXXXX)
python3 scripts/harness.py init \
  --task harness/tasks/unramified-symplectic-strict.json \
  --state "$task_parent/prove" --freeze-headers --activate
bash scripts/check.sh --stage progress
```

4. 打开该次 `progress.json`，按顺序证明六项，每项完成后用 `bash scripts/check.sh --stage progress` 刷新。全部完成后运行 `bash scripts/check.sh`，要求 `VERIFIED`，其中包括实际根模块构建、类型检查、原文用例和原 `Audit.lean` 的传递公理检查。独立 reviewer 对照第 6、20、21、23 页及最终文件复核源假设、坐标次序和严格性，记录报告后交付。
5. 下一轮将 `Unramified.reduction`、`Unramified.clifford_inclusion` 给出的实际 $j$ 和 `projectiveSymplectic_mk` 接为交换图：$\mathrm{label}(j(g))=\iota(\mathrm{reduction}(g))$。由 `pauli_exact` 的满射和二元标签投影的满射，给出 $G_{F,n}$ 中无法出现的 Clifford 标签及对应真包含。这一步验证 §7.2 强调的 $k$ 线性障碍。
