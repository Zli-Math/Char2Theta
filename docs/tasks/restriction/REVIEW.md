# 定理 3.5 独立审查

**结论**　定理 3.5 与模二同余原像上的不可约性判据通过独立数学审查。公开结论给出原格表示的等变分解、每个分量的不可约性、分量间的不同构以及两个准确指数。首个证明快照的建立时序有一项流程差异，见下文。

## 版本与范围

审查于 2026-11-16 进行。原文是 2026-10-09 版研究笔记，第 3 页 §1.3 给出约定，第 8–9 页给出 §3.3。审查对象是工作树，Git HEAD 为 `288ff63f6711a7eff0ad44c3617587c31714f940`。工具链为 Lean 4.32.0，Mathlib 为 `81a5d257c8e410db227a6665ed08f64fea08e997`。

| 核对文件 | SHA-256 |
| --- | --- |
| `docs/Char2Theta.pdf` | `72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc` |
| `Char2Theta/Section3/Restriction.lean` | `fc764fae95de9e021bd5cc2b18cd76912caae2e3c4b8c3f8461f26a8124dc81f` |
| `Char2Theta.lean` | `c53059732e4b8f99a464db10107163eb99a56583cfa4be6e99fc2eb239a235a8` |
| `harness/SourceContracts.lean` | `b0ec468849928a3a0e71c1f63711ed4165b1ebeeeadf1513ff95f08f61c12c0c` |

## 数学核对

- **对象与假设。** §1.3 明确固定有限扩张 $F/\mathbf Q_2$、正整数 $n$ 和导子式 (1.2)。从总入口仅给出域扩张、正秩与该导子等式即可调用两条公开定理，范数和 Borel 结构由项目实例给出。`DyadicTopology.lean` 的 `metaplecticKlevel` 拉回模有理整数 2 的约化核，`metaplecticKlevel_le` 说明整个原像包含于原紧子群。`Subgroup.subgroupOfEquivOfLe` 给出候选声明的群与该完整原像的群同构。`tauL` 是第一章在 `LocalLatticeSpace` 上的 Weil 格作用。
- **等变分解与维数。** `Restriction.lean:19` 的 `HasMultiplicityFreeBlocks` 要求双射复线性映射，对每个群元、向量和分量满足等变公式。指标有限，函数积给出有限直和。每个分量的载体是 `Fin d → ℂ`，其复维数为 $d$。Mathlib 的 `Representation.IsIrreducible` 使用子表示格上的 `IsSimpleOrder`。`Pairwise` 与 `IsEmpty ((σ i).Equiv (σ j))` 排除不同指标间的一切表示同构。
- **证明。** `Restriction.lean:356` 从导子配对的理想零化子导出 $B^n=(J^n)^\perp$。实际像等式 `metaplecticLevelTwo_tauL_image` 提供纯平移及纯调制。一般群元的相位在 $y-t$ 取值，与 `X_tZ_c` 的作用次序一致。沿 $B^n$ 使用 Mathlib 的有限加法特征基 `AddChar.complexBasis` 变换。调制与 $B^n$ 上的平移特征区分联合坐标，而每个块内的平移传递移动 delta 基，由此分别得到不同构和不可约性。
- **计数与分歧。** 两个指标因素各有 $q^{n\lfloor e/2\rfloor}$ 个元素，故分量数为 $q^{2n\lfloor e/2\rfloor}$。分量内坐标数是 $|J^n/B^n|=q^{n(e\bmod 2)}$。独立 Lean 调用核对二者的乘积等于 $q^{en}$。`theorem_3_5`（第 467 行）将限制的像精确连到上述算子群。`levelTwoTau_irreducible_iff`（第 513 行）使用 $q>1,n>0,e>0$ 和 `Nat.pow_eq_one` 得到不可约当且仅当 $e=1$。
- **未覆盖的原文。** §3.3.1 的重数空间、商群作用、式 (3.8) 的评价同构，以及 §3.3.2 的射影下降障碍都保留在后续任务。原文还把惯性群和交织余循环的具体确定列为开放问题。项目覆盖表区分了这些内容和本轮两个已审定理。

## 验证证据

1. 对照上次推论 3.4 的交付源码，全部先前数学模块、工具链锁、检查器与原 `Audit.lean` 一致。检查了总入口导入、专题和全局目标清单、覆盖行及 `SourceContracts.lean:270` 起的两项展开契约。
2. 在项目之外输出编译物，实际执行 `lake env lean -o /private/tmp/ch35-review-20261116/Char2Theta/Section3/Restriction.olean Char2Theta/Section3/Restriction.lean` 编译首个快照对应的完整模块。用它重建总入口，重放 `harness/SourceContracts.lean` 和原 `Audit.lean`。以上各步均通过。首个快照的独立审计覆盖 2727 个项目声明，含私有声明和生成声明。允许的传递公理为 `propext`、`Classical.choice`、`Quot.sound`。
3. 最终候选构建完成后，在其实际总入口运行 `lake env lean /private/tmp/ch35-review-20261116/Independent.lean`，退出码 0。该检查包含完整原像的群同构、原始导子条件下的展开结论、分量载体的 `Module.finrank`、总维数一致性、$e=1$ 与 $e>1$ 两个方向。`#print axioms` 对新定义和两条公开定理均返回上述三个公理。
4. 从首个冻结版本到最终候选，逐行比较只出现任务允许的两个公开证明体修改。全部辅助引理和陈述逐字一致。在上述独立编译环境中重新提取最终两个证明体，临时换名以便与已导入声明并存，并将私有辅助引理解析为同一内核常量。两个最终证明通过 Lean 检查，第二条调用新重放的第一条，传递公理仍为上述三项。
5. 最终候选的外部证明快照全检 `proof/runs/20261116-022026-55514f04/result.json` 为 `VERIFIED`。陈述契约、静态导入、构建、环境目标、证明进度、原文契约和最终公理审计均成功。末次 `06-audit.log` 记录 **2728** 个项目声明，包含私有及自动生成声明，均仅用允许的三个标准公理。
6. 最终交付快照 `delivery-final/runs/20261116-022332-ab57065a/result.json` 为 `VERIFIED`。该快照的全局清单含 1457 个目标，导入、构建、环境、原文契约及公理审计各阶段退出码为 0，审计记录同为 2728 个项目声明。

## 审查发现

**P2，证明基线建立的时序。** `proof/runs/20261116-015914-14d58336/progress.json` 在创建首个证明快照时已经将两条公开定理记录为 `completed`，初始快照中两条证明体均完整，模块 SHA-256 为 `8e1de21e267fb594361bc0b5305323cc6228bc1dce8ecb1fe6a2aeb2513c878c`。该快照记录了初始完整候选以及此后两处证明体的修改。项目所要求的首次证明写作前陈述冻结缺少同期记录。下次新增定理宜在初始证明前冻结公开陈述和定义。此项涉及过程追溯，本轮两条陈述已按原文独立展开核验。

数学审查无待修复项。上游 Lean LSP 工具未在本次审查环境提供，机械核验使用固定版本 Lean 命令行。先前各章只追溯了本轮调用的接口与公理依赖。审查只读项目，报告和独立核验工作文件位于项目外。
