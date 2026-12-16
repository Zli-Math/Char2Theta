# 独立审查：实际 metaplectic 拓扑与光滑 Weil 作用

审查日期：2026-11-04。审查者未参与实现，仅检查原始与最终源码、原始数学材料、固定依赖及验证日志；未修改项目源码，未继续委派。本报告针对下列候选文件的确切内容，不以作者的完成声明作为证明依据。

## 版本与范围

原始归档提供的 Git 基线标识为 `288ff63f6711a7eff0ad44c3617587c31714f940`。候选为未提交的归档，没有独立 Git 提交号；因此以基线加文件 SHA-256 标识本次审查版本：

| 文件 | SHA-256 |
| --- | --- |
| `Char2Theta/Section1/DyadicTopology.lean` | `8160f2097ad148ea02ff5ebc1f787a237de2d076d91ab87d57fe8f33bf6a9797` |
| `Char2Theta.lean` | `0599475884d04b802090da05794069f81d7cfe8c8cdc068be6eae4fdfd378505` |
| `README.md` | `cea03b926d88361ffe0c14968cf2f67200a4fb2cd48072b1aac37a379025ad04` |
| `harness/tasks.json` | `eb64c012ac2974d8855f4250989df6ce47cd3192ea12451cd8292203b777dc36` |
| `harness/tasks/metaplectic-topology.json` | `5522a81957aa0ab9cdae88e0907cd70e4c3866b699245d9dbb0e44318b26124d` |
| `docs/tasks/metaplectic-topology/PLAN.md` | `5d0263ff3e4de689b93bdfd750ca9114dabcfe406c373b9556277e2a4eb32009` |
| `docs/tasks/metaplectic-topology/STATUS.md` | `35cf3d0d689cacc097d836ca708b4167422f799b94acb2a6c9b76da8a967ae33` |
| `docs/tasks/metaplectic-topology/VERIFICATION.json` | `63223dc6e1afeffdd6729b9f20de9fae17dece53df5e5b6121549595a778f71c` |

数学审查覆盖新增文件全部 695 行及 25 个定理，并检查其依赖的原实际交织群、导出群、投影、测试函数表示、平方特征、精确符号核和归一化定义。比对总入口与 README 的增量；交付复核进一步检查 `docs/tasks/metaplectic-topology/STATUS.md`、`VERIFICATION.json` 及实际项目的最终完整验收日志。原始参考为 `docs/Char2Theta.pdf` 第 2 页第一章的光滑表示约定及第 3 页 §1.3；第 3 页同时作了图像核对。PDF 的 SHA-256 为 `72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc`。

工具链为 Lean `4.32.0`，Mathlib 锁定提交 `81a5d257c8e410db227a6665ed08f64fea08e997`。原有数学源码、工具链、依赖锁与 `Audit.lean` 的文件比对未发现改动。

## 总体结论

**在本次限定范围内审查通过，未发现需要修复的数学错误、目标替换、额外数学假设或公理缺口。** 新增结论确实是原实际导出群到完整辛矩阵群的拓扑二重覆盖，以及同一拓扑下原 Schwartz–Bruhat 作用的光滑性和 genuine 性。保留一项不影响结论的可选实例清理建议。此结论不表示原文 §1.3 的全部接口已经完成。

## 主要核对结果

1. **对象与假设保持一致。** `DyadicWeil.lean:2340` 的 `localIntertwinerGroup` 仍由实际辛矩阵与实际 L² 酉交织算子组成；`localIntertwinerDerived` 仍为该群的 mathlib 导出子群，`derivedIntertwinerProjection` 与 `derivedIntertwinerSchwartz` 沿用原定义。`DyadicTopology.lean:516` 只在原底层群上定义新拓扑。最终覆盖及二元素纤维使用 `0 < n`，与原文 `n ≥ 1` 一致；有限 dyadic 扩张及 `HasConductorFour` 沿用原条件。后者仍表达 `ψ(a𝒪)=1` 的导子条件，没有替换为 `ker ψ=4𝒪`。额外的秩一 Borel 实例在内部构造，不构成新的数学假设。

2. **拓扑确实被最终结论使用。** `DyadicTopology.lean:27–88` 以原投影和全部测试向量的离散轨道共同诱导拓扑，并证明连续映射的刻画、群运算连续性和忠实作用下的 Hausdorff 性。独立 scratch 的显式参数输出确认：`derivedIntertwinerProjection_isCoveringMap` 的源拓扑参数为 `derivedIntertwinerTopology`，目标拓扑为 `K F n` 从有限矩阵空间继承的标准子空间拓扑；`derivedIntertwinerSchwartz_smooth` 的拓扑参数也为同一新拓扑。因此不存在未生效的 `letI`。文件没有安装覆盖原算子范数子空间拓扑的全局实例；README 对这一点的说明准确。

3. **局部恒定性没有丢失支撑或归一化条件。** `DyadicTopology.lean:258–352` 对紧支撑使用 tube lemma；一般换元引理同时使用正向和逆向族的连续性，处理了支撑移动后的两侧。二次相位在支撑外为零，支撑上由原字符的局部恒定性统一控制。归一化换元保留原正 Haar 模数平方根，利用非零 delta 向量及既有 L² 范数等式确定局部不变的标量，没有省略 Jacobian 因子。`isSquare_mem_nhds_one` 使用有限扩张的既有完备性及 `2 ≠ 0`；补充的非平凡赋范域结构保留原 `NormedField`，不更换局部域拓扑。

4. **Bruhat 坐标与平方特征衔接严密。** `DyadicTopology.lean:104–239` 从既有分解取得坐标，再证明它们等于下左块的有理矩阵表达式，因而连续性不依赖“选择函数自动连续”。`355–513` 从平方类不变性推出平方指数特征的局部恒定性，并通过既有唯一性把 Bruhat 公式接回原 `localIntertwinerSquareCharacter`。`380–398` 的导出群等于平方特征核的结论使用已证明的满射性与正秩精确符号核，没有把欲证的拓扑性质作为前提。

5. **局部截面足以推出真正的覆盖。** `DyadicTopology.lean:533–603` 在给定实际提升处固定一个实际标量，并取平方特征值等于 1 的开集，使所得词确实落入原导出群；它证明截面连续、投影等于恒等和截面经过给定提升。`606–640` 用 Weyl 点上的截面和群平移证明投影开性，因此不需要预先为所有辛矩阵另建坐标图。`643–658` 结合连续、满射、开映射以及 Hausdorff 群中的有限离散核，使用 Mathlib 的 `isQuotientCoveringMap_of_isDiscrete_ker_monoidHom` 得到 `IsCoveringMap`。`661–673` 对同一投影的每一个纤维证明 `Nat.card = 2`；并非只有代数核计数，也没有把余域改为投影像。

6. **光滑性与 genuine 性针对原表示。** `DyadicTopology.lean:676–692` 证明原 `derivedIntertwinerSchwartz` 的每个向量稳定子开，以及原非平凡核元在测试函数上作用为负恒等。光滑性直接来自所定义拓扑，但其与标准辛矩阵拓扑的覆盖相容性已由前述实质证明建立，故并非仅通过任意赋予离散群拓扑实现目标。结论不声称完整 L² 空间中的任意向量都是光滑向量。

7. **范围与表达一致。** `README.md:122–131` 和总入口正确标明新覆盖与光滑性成果，同时保留统一原文命名、其余规范提升、`τ_L` 与 `K`-type 接口的未完成范围。新增文件沿用原对象名称、变量与英文声明说明，中文模块导读与项目风格一致。未发现影响阅读或逻辑的重复论证；一般作用拓扑和紧支撑族引理有明确的独立用途。

8. **交付文档已复核。** `docs/tasks/metaplectic-topology/STATUS.md` 的数学范围、原对象、正秩条件、拓扑及光滑性表述与源码相符；`VERIFICATION.json` 的最终状态、工具链、依赖版本、目标数、导入模块数、公理审计数与实际目录原始日志相符。两个文档的候选与实际目录内容逐字节一致，版本哈希已列入上表。LSP 关闭信息的证据措辞经修正后，明确区分已归档诊断记录与未单独归档的会话观察。

## 按严重性列出的发现

### 确认错误

最终交付版无未解决的确认错误。未发现 P0/P1/P2 级别问题；交付复核发现的以下 P3 证据措辞问题已经修正并复核。

### 已修正：P3，LSP 关闭状态的归档范围表述

- **位置：** `docs/tasks/metaplectic-topology/STATUS.md:13` 与 `VERIFICATION.json` 的 `lsp` 字段。
- **证据：** 修订前状态说明称退出状态另有保留，但指定的 `lsp.jsonl` 仅含 MCP 请求与响应，未包含关闭进程的原始退出记录或 stderr。最后一次已归档诊断确为 `success=true`、无超时、仅 warning，但它不能证明关闭退出码或清理警告。
- **影响：** 影响运行证据的可复查范围；不影响 Lean 数学结论、正式构建或公理审计。
- **修正与复核：** 最终 STATUS 明确关闭警告与退出码仅见会话工具输出，未另归档原始记录；JSON 增加 `raw_log_scope`，把关闭信息放入 `shutdown_session_observation` 并标明 `original_record_archived=false`。已核对最终两份文档及实际目录副本，措辞与归档事实一致，无须改动数学源码。

### 可选改善：P3，去除一个未使用的实例参数

- **位置：** `Char2Theta/Section1/DyadicTopology.lean:182`，`symplecticBigCell_coordinates_continuous`。
- **证据：** 正式 `lake build` 输出 `linter.unusedSectionVars`，指出自动包含的 `[FiniteDimensional ℚ_[2] F]` 未被该定理使用。
- **影响：** 对当前主结论没有影响；最终局部域目标本来就在有限扩张条件下。仅使此辅助连续性引理的接口比证明实际需要的条件略强。
- **建议：** 可在后续接口整理中添加相应 `omit ... in`，并按项目要求建立新陈述基线和复核调用。无需为本轮验收临时修改已冻结接口。

另一个 `DyadicWeil.lean:4673` 的同类警告来自未修改的既有源码，不属于本轮新增问题。

### 未核实疑虑

未发现需要作为开放缺陷列出的具体疑虑。下述验证边界仍然适用，不能将“本轮未发现问题”解释为对所有历史形式化作了重新数学审查。

## 验证证据与限制

- 已读取正式完整运行 `20261104-140947-b34f88ef` 的 `result.json` 及原始构建、公理日志：最终状态为 `VERIFIED`，所有记录的命令退出码为 0，无超时，构建完成 `3732 jobs`。审查了冻结 checker 的执行分支：`VERIFIED` 仅由 `--stage all` 产生，该分支包含陈述/定义契约、静态导入覆盖、构建、最终环境目标及类型检查、公理审计和结束时文件一致性检查。较早的 `20261104-140655-c3b7abcc` 为 `BASELINE_CREATED`，不作为最终验收通过证据。
- 冻结 checker 与项目的未修改验收脚本内容一致；既有数学文件的独立差异比对补充了新任务基线的保护范围。没有仅采信候选文档所声明的成功状态。
- `Audit.lean` 审计了 `1910` 个项目声明，含私有和生成声明，仅允许 `propext`、`Classical.choice`、`Quot.sound`。独立运行的 scratch 另对覆盖、纤维计数、光滑、genuine、局部截面、Hausdorff 群拓扑、平方邻域和归一化换元局部恒定性共 8 个关键定理执行 `#print axioms`，得到同一标准公理集合。新增文件静态检查未发现 `sorry`、`admit`、自定义公理或不安全证明入口。
- 独立审查环境没有可直接调用的 Lean LSP MCP；独立类型/公理核对通过项目根目录的 `lake env lean` 完成。补充复核读取了已归档的 LSP 请求/响应，但未读取聊天记录，也未独立验证未归档的关闭退出码或清理警告；最终交付文档已明确这一证据边界。没有并发启动另一份 `lake build`，也没有修改或推送源码。
- 本轮对新增证明作完整阅读，对既有依赖检查了相关定义、接口和关键连接；未重新逐行审查所有已有 Stone–von Neumann、Pfister 算术和精确符号核证明。公理审计及构建检验覆盖这些依赖，但不替代它们各自的数学审查。
- 本轮不证明新拓扑等于自动继承的算子范数拓扑，也不补充强算子拓扑比较、所有 L² 向量的光滑性、统一 `Mp(W)` 命名、全部规范提升、`τ_L` 或 `K`-type 接口。当前文档没有把这些项目列为本轮完成成果。
- 验收使用固定依赖的既有缓存，不等于从空缓存重建全部 Mathlib 依赖。
- 实际项目的最终完整运行 `20261104-141406-e9d1c471` 已独立核查：状态 `VERIFIED`，全部阶段退出码为 0，无超时，构建完成 `3732 jobs`，公理审计仍为 `1910` 个声明。实际项目中的 7 个记录文件哈希与审查版本一致；实际 Git HEAD 仍为基线 `288ff63f6711a7eff0ad44c3617587c31714f940`。最终环境原始日志含 11 个导入项目模块和 25 个目标，与交付 JSON 的统计一致。最终冻结 checker 与已审查的 checker 内容相同。随后修订的交付说明只澄清日志证据范围，未改动 Lean 源码、工具链或依赖。
- 审查结论绑定上列源码与交付文档哈希；若其后发生实质修改，应复核受影响部分并更新报告。
