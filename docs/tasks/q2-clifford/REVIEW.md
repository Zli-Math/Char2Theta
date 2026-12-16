# §4.1 式 (4.1) 独立审查

**结论**　数学结论通过审查。正秩时，标准 Pauli 群在原格空间上的作用忠实嵌入完整 Weil 像，自然模二约化满射到 `Sp₂ₙ(𝔽₂)`，其核恰为该 Pauli 像。完整 Weil 像的中心恰为同一空间上的 `μ₄I`。四个先行冻结的原文命题均有 Lean 证明，四次逐引理检查点及两份最终 `VERIFIED` 回执均可核查。证明体冻结流程有一项差异，见下文。

## 版本与范围

原文为 2026-10-09 版第 3 页的秩与导子约定，以及第 9 页 §4.1 的首段和式 (4.1)。被审源码是 `Char2Theta/Section4/Q2Clifford.lean`，SHA-256 为 `0990bc70c590338b8d78a5ec018dbc0a020c9d7aa111e0d48ecb8ab3d6143e84`。工作树、`stage-4/source` 与 `delivery/source` 的该文件逐字节一致。Git 基点为 `288ff63f6711a7eff0ad44c3617587c31714f940`，工具链为 Lean 4.32.0，Mathlib 为 `81a5d257c8e410db227a6665ed08f64fea08e997`。前三章的 20 个数学模块、`Audit.lean`、检查器和依赖锁与上次 `char2theta_multiplicity_20261116/delivery/source` 一致。

## 原文与箭头

- `Q2Clifford.lean` 第 36 行由 `ef=[ℚ₂:ℚ₂]=1` 得到 `e=f=1`，继而得到 `J=R`，并给出 `R≃+*𝔽₂` 和 `A≃+*ℤ/4`。这两个结论都保留环运算。第 3 页规定的 `n≥1` 与式 (1.2) 的导子条件是后续定理的输入，未加入特定字符值、同余核、中心或分裂假设。
- 第 20、23、29、54 行沿用第三章的 `tauL` 在原格空间上的实际算子像与 `fullPauliEquivPauli` 的坐标。`Heisenberg.lean` 的 `latticePauliEquiv_intertwines` 把这组坐标与第一章的标准 Pauli 作用交织。通过两个 Heisenberg 商映射的满射性及 `e=1` 时缩放子群等于全群，`pauli_kernel` 在同一可逆算子群中识别核和 Pauli 像。
- 第 85 行同时要求两条箭头的来源、左箭头单射、`Function.MulExact` 和右箭头满射。左箭头仅将上述作用的陪域限制为 Weil 像。右箭头逐项把第三章的约化矩阵送至 `𝔽₂`，经唯一的 `𝔽₂→R` 环同态转回正好是 `latticeWeilReduction`。第三章的 `latticeWeilReduction_spec` 将它接回原 metaplectic 积分辛投影逐项模二，`MonoidHom.mulExact_iff` 给出 `ker p = range ι`。
- 第 121 行特化第三章定理 3.3。`Subgroup.center` 的参数为原 Weil 表示的完整算子像 `G`；右端是四次单位根经 `latticeScalar` 的实际标量算子像。覆盖范围截止式 (4.1)。

## 已确认的流程差异

`stage-0/baseline.json` 为 `integrity` 模式。证明开始前，四个命题的完整内容已保存在 `stage-0/source/harness/SourceContracts.lean` 的 `Q2Targets` 中，目标名和顺序保存在受保护的 `harness/tasks/q2-clifford.json` 中。第零阶段 `source-semantics` 已编译这些命题，数学模块当时仅有三个定义。后续各阶段的原文契约以第零阶段为字节前缀，每阶段新添一条正式定理及其原文调用，既有定义和已完证明逐字保留。

**流程发现（中等，仅影响历史取证）**　`stage-0` 的 `editable_proofs` 为空，`stage-1` 至 `stage-4` 的 `prove` 基线分别在已有第 1、2、3、4 个完整定理时建立。同一份 `prove` 基线先冻结四个具名定理头、随后只修改四处证明体，是项目 `AGENTS.md` 与 `harness/README.md` 给出的更严格流程。本轮记录支持“先冻结原文命题，再逐项加入证明并检查”。将两者区分记载即可准确描述历史。数学陈述、两条箭头和最终审计均通过。

## 逐引理及最终检查

外部记录位于 `review/char2theta_q2_clifford_20261116`。下表以 `runs` 目录中的实际回执编号表示各检查点。第零阶段在 11:48:54 建立；其后每个阶段均在前一检查点完成后增加相应定理。

| 阶段 | 经核查的回执 | 结果 |
| --- | --- | --- |
| 0 | `20261116-114720-e1e9ab1e` | `BASELINE_CREATED`，四个命题已编译，零个本轮定理证明 |
| 1 | `20261116-115207-146d9ade` | `STAGE_PASSED`，`parameters` |
| 2 | `20261116-115511-c549e17f` | `STAGE_PASSED`，累加 `pauli_kernel` |
| 3 | `20261116-115750-d52ac51e` | `STAGE_PASSED`，累加 `equation_4_1` |
| 4 | `20261116-120025-60a80982` | `STAGE_PASSED`，累加 `center_eq_mu4` |
| 本轮最终验收 | `stage-4/runs/20261116-120030-398213ad` | `VERIFIED`，7 个目标，含上述 4 个定理 |
| 项目交付验收 | `delivery/runs/20261116-120041-f24189f3` | `VERIFIED`，1,484 个目录目标 |

两份最终回执的 `lake build` 都成功完成 3,828 项构建工作。导入与环境覆盖、冻结原文公式回放、源码契约和 `Audit.lean` 均通过。审计覆盖 2,834 个含私有及生成项的声明，传递公理限于 `propext`、`Classical.choice`、`Quot.sound`。逐引理记录为四个目标分别给出同样的三项公理。构建日志中的 linter 警告来自与上次交付相同的前三章文件。

## 独立执行

独立审查使用 `pdftoppm` 渲染并查看原文第 9 页，读取第 3 页的全局条件，比较了前次交付、每次冻结、最终工作树的源码和受保护命题，并逐阶段读取 `result.json`、`progress.json`、构建与公理日志。使用项目固定的 Lean 4.32.0 从 `import Char2Theta` 实际运行 `#print axioms`，`equation_4_1`、`center_eq_mu4` 的输出均为上述三项标准公理，退出码为 0。

独立运行 `lake env lean -DwarningAsError=true /private/tmp/q2cliff.ghWhIN/Pullback.lean`，退出码为 0。逐行比较确认该探针与 `ReviewerProjection.lean` 的变量、假设和结论相同。它将式 (4.1) 右箭头的系数相容等式在原格表示算子 `τ_L(g)` 上求值，再应用 `latticeWeilReduction_spec`。对每个积分 metaplectic 元 `g`，所得矩阵恰为其原积分辛投影的逐项模二约化 `metaplecticReductionTwo g`。同次运行显示 `parameters`、`pauli_kernel` 的公理依赖也恰为上述三项。四个新定理均已独立查询公理，右箭头拉回原积分投影的核查现已通过。除上述流程差异外，未发现需要修改证明的数学问题。
