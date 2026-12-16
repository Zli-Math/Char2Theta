# 精简清单与保留接口

数学模块由 17 个合为 15 个；包含总入口与 Audit 的 Lean 文件由 19 个变为 17 个。原 `Section2.FixedVectors`、`Section2.Cocycle` 按依赖顺序合入 `Section2.LevelFour`，集中命题 2.2–2.4、式 (2.6) 和非零复系数二上同调类。保留全部迁移声明的全名，更新当前任务清单的模块／文件位置，历史审查及冻结快照不改写。

删除集合的源码引用与编译后的类型、证明依赖已逐项检查，没有集合外调用。删除的 12 项声明如下：

| 删除项 | 保留的内容或替代入口 |
|---|---|
| `invariant_inverse_of_finiteDimensional`、`invariant_of_group_generators` | 原先只为下述条件性接口服务；实际全积分原像的格稳定性由 `localIntertwiner_lattice_stable` 证明。 |
| `LatticeGeneratorFormula`、`LatticeGeneratorFormula.stable` | 保留真实根算子、Fourier 算子及其独立稳定性定理；实际规范根公式见 `CanonicalRoots`。其生成的构造子／消去器随辅助归纳类型删除。 |
| `lattice_stable_of_generatorFormulas`、`latticeSubrepresentationOfGenerators`、`latticeRepresentationOfGenerators`、`latticeRepresentationOfGenerators_apply` | 原先需要另给环境表示、生成性和算子公式；现使用实际 `integralIntertwinerLatticeSubrepresentation`、`integralDerivedIntertwinerLatticeRepresentation`、`tauL`、`tauLInclusion`。 |
| `latticeLongRootRepresentation`、`latticeShortRootRepresentation`、`latticeShearRepresentation` | 保留三个实际格算子；规范根同态及与 `tauL` 的公式给出真实群作用，`*RootRepresentationMod` 保留有限参数表示。 |
| `localFourierOperator_generatorFormula` | 只把已证限制公式包装成上述辅助归纳类型；保留 `localFourierOperator_lattice_eq` 和准确的有限 Fourier 标量公式。 |

通过编译环境的 importGraph 检查，删除 15 条传递冗余导入。总入口不再重复导入已由 Heisenberg 分支引入的 Clifford。未修改工具链、依赖锁、Audit、checker、Inspect 或项目 skill。

更新当前导读及 README 中过时的“精确核／Pfister 平方／规范根作用／Weyl 标量尚未完成”说明。环境交织群的核是整个单位圆，只有其实际导出群的核才是二符号；相应注释明确作此区分。未更改所保留的定义、定理条件或证明策略。

原文对应及未完成事项见 `COVERAGE.md`。最终验收结果见 `VERIFICATION.json`，独立审查及分域报告见 `REVIEW.md` 与其链接。没有因精简而宣称新增论文定理；没有提交或推送。
