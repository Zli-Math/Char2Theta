# 独立审查报告：Schrödinger 中心化子阶段

审查日期：2026-10-21。审查者为未参与撰写、隔离上下文启动的 reviewer；没有委派其他 agent，没有修改候选源码。

**当前状态：v3 候选及实际交付路径 v4 的数学、文档与冻结全检复核完成。标量性阶段通过独立审查；§1.3 最终目标仍有下述 P1 范围缺口。**

## 版本与范围

- 原始目录：`/private/tmp/char2theta-metaplectic-final-20261021/original`。
- 候选目录：`/private/tmp/char2theta-metaplectic-final-20261021/candidate`。
- 实际交付目录：`/Users/zheli/科研/AI4MATH/Char2Theta`；该目录中的受审查文件与候选版本逐字节一致。
- 原始 `Char2Theta/Section1/DyadicWeil.lean` SHA-256：`4eae6ef2a0802a70a16d5d1fbde3ff0a2531d37d5251f80eb13de3bf7d20f819`。
- 本次复核的最终候选文件 SHA-256：`ae5bd240ec84f277832ddc6ded4bde03ae019e7833c1711ed0e87e4a8c388835`。

实质审查覆盖该文件新增的 “Scalarity of the Schrödinger commutant” 全节（约第 3228–3587 行）、更新的文件导读，以及 README、任务板、任务清单和 PLAN。结合原有 `LocalL2`、Schrödinger 作用、Fourier 反演、Haar 归一化、标量嵌入、交织群及其实际导出子群检查语义与证明依赖。原有数学定义、陈述和证明未因本次补充而改写；原有部分的改动仅为文件导读增加本轮成果说明。

原文依据为本地 `docs/Char2Theta.pdf` 第 3 页 §1.3、第 4 页式 (2.1) 与 §2.1；已提取并目视核对这两页。另核对 [Takeda–Wood §1.3](https://arxiv.org/html/1506.05445#S1.SS3) 关于导出群二重覆盖与根提升的说明。

受审查辅助文件的 SHA-256：

| 文件 | SHA-256 |
|---|---|
| `README.md` | `c0280a06197dc74e3a25a2bc72401651b29531f1c0e8ea8331f81eb5be9b1b68` |
| `harness/tasks.json` | `9fe0de2eb2332ef2fc9509861589323d126c99a8aba58440827e1dab16bc8f29` |
| `harness/tasks/metaplectic-commutant.json` | `31dffae5e072955e5f51049c925600b3e012246c96e2a64f5a001bba8a10056c` |
| `docs/tasks/metaplectic-commutant/PLAN.md` | `814518db601b87ecf72b2b7620c3502204ae2dad1985279bad81729637b1408a` |
| `docs/tasks/metaplectic-commutant/VALIDATION.md`（最终验收文稿） | `8422023fce5a195272bf86f2f3ced1238e400d8db8af62d8b6e4982df7031566` |

## 总体结论

新增标量性阶段的数学论证正确，结论与声明的假设相匹配；复核修订后没有发现尚待修复的代码正确性错误、积分条件缺失、符号或归一化错误。该阶段实际证明了完整 L² 的有界 Schrödinger 中心化子为标量、环境投影核恰为单位圆标量像，以及实际导出核的标量性和中心性。

**用户要求的 §1.3 最终目标尚未完成。** 本轮成果不能代替实际导出核恰为二元群、具体 metaplectic 二重覆盖及规范提升的构造。此项是已确认的交付范围缺口，并非对已完成标量性证明的疑虑。README、PLAN 与任务板对此的现行表述准确。

## 按严重性列出的发现

### P1：已确认、未解决——尚未完成请求的二重覆盖目标

**位置：** `DyadicWeil.lean:3555`、`:3568`、`:3577`；`harness/tasks/metaplectic-commutant.json:4`；`docs/tasks/metaplectic-commutant/PLAN.md:41`；`README.md:116`、`:117`、`:181`。

**证据：** `localIntertwinerProjection_ker_eq_scalar_range` 识别的是环境交织群投影核与全部 `unitary ℂ` 标量像。`derivedIntertwinerKernel_scalar` 对实际导出核给出的结论仅为存在单位标量，`derivedIntertwinerKernel_central` 给出的结论为 `Commute a b`。实际导出群仍是既有 `commutator (LocalIntertwiner ...)`（第 2482 行），不是另行假设的二重覆盖。检查其定义、原有投影满射定理与本轮完整增补，均没有找到把该标量限制为 `±1` 或证明负恒等算子属于实际导出群的结果。本轮也没有完成全部规范根提升及对应 Weil 表示的识别。

**影响：** 核为中心标量子群并不确定其阶数；即使投影满射，也不能据此得出二重覆盖或覆盖核非平凡。不能将任务 `metaplectic-commutant` 的验收通过报告为 §1.3 最终目标完成。

**所需修正：** 延续现有实际导出群，在原文 `n ≥ 1` 条件下证明核标量的二阶约束及负恒等算子的存在，再完成规范提升和表示的识别。完成前应保留总任务未完成状态。当前文档已采取后一项准确标记，但数学缺口仍未填补。

### P3：已确认、已修复——允许 n=0 的定理不应将空间一概称为无限维

**初版位置：** `DyadicWeil.lean:3508` 的 `localSchrodinger_commutant_scalar` 文档串。

**证据与影响：** 定理的参数为任意 `n : ℕ`，PLAN 亦明确覆盖 `n=0`。此时 `Fin 0 → F` 是单点，完整 L² 是一维；初稿的 “infinite-dimensional Hilbert space” 不适用于全部允许参数。这只影响说明文字，不影响定理真假。

**修正与复核：** v3 已改为 “actual full L² Hilbert space”。检查修订后的陈述和证明，未增加条件或改换对象，此项关闭。

### 可选改善：重复心跳预算已清理

初版点乘识别证明在声明外层与证明体内重复设置 `maxHeartbeats 800000`。v3 保留第 3347 行的声明级设置并删除内层重复设置；证明步骤仅相应退缩进，没有数学变化。此项不构成正确性问题，已完成复核。未发现需要进一步压缩而影响交付的重复论证。

## 实质数学检查

1. **对象与假设。** `LocalL2` 是原来的 `Lp ℂ 2 (latticeFourierHaar F n)`，并非人为定义的测试函数闭包。新增定理保持有限 dyadic 扩张、既有范数拓扑及 `HasConductorFour` 条件，没有增加不可约性、Stone–von Neumann 结论或核大小假设。`n=0` 的标量性结论本身成立；二重覆盖仍须使用原文的正秩条件。
2. **Bochner 积分与有界性。** 第 3250–3316 行利用强连续 Schrödinger 轨道、连续紧支撑权重和 Haar 测度构造实际积分。加法使用已证可积性；范数估计给出权重 L¹ 范数乘向量范数。连续线性映射与积分交换亦使用可积性，未将不可积表达式形式操作为期望结果。
3. **Fourier 符号与测度。** 第 3319 行取负调制参数 `(-x,0,0)`；结合原作用 `ψ(t+2x·z−x·y)φ(z−y)`，其核为 `ψ(−2x·z)`。第 3349 行的点乘识别用同一自对偶 Haar 测度和既有 `F²f(z)=f(−z)`，在 `−z` 处应用反演。没有丢失反射、因子 2 或 Haar 标量。
4. **积分交换。** 点乘识别和秩一分解都先证明双变量被积函数连续及紧支撑，再调用 mathlib 的积分交换定理。使用的支撑分别落入 `supp(Ff) × supp(k)` 和 `supp(h) × supp(k)` 的紧闭包积；不存在仅凭形式交换两重积分的缺口。
5. **秩一分解。** 第 3402 行的紧开截断在两个测试支撑的差上等于 1。第 3414 行证明 `M_f C_h M_conj(g)` 等于 `u ↦ ⟨g,u⟩f`；`z−a` 换元与 Haar 平移、取负不变性匹配。mathlib 的内积在第一变量共轭线性，因此 `schwartzConjugate g` 的位置正确。
6. **标量性与核。** 第 3490–3525 行先推出交织算子交换所有测试秩一算子，以非零 delta 向量计算唯一候选标量，再用连续性和测试函数稠密性扩展到整个 L²。第 3528 行从酉性及非零向量推出标量模长为 1；其后复用既有标量嵌入、投影核归约及算子忠实性，得到环境核相等和实际导出核中心性。没有从中心性跨越到未经证明的二阶结论。

新增 API 复用了 mathlib 的连续线性映射、Bochner 积分、稠密性、`InnerProductSpace.rankOne`、酉群及子群工具；没有新增外部公理或替代表示空间。节标题、记号和英文声明说明延续文件现有风格。文件导读新增的结果说明与实际代码相符。

## 机器验收证据

审查者直接检查外部冻结 checker 及其原始日志，没有依据作者自报成功状态作判断。为避免与主进程并发重建同一候选，审查者未另行重复 `lake build`。

- 实际工具版本：Lean `4.32.0`，commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`。
- 实际 mathlib HEAD：`81a5d257c8e410db227a6665ed08f64fea08e997`；依赖工作树无修改。
- `lean-toolchain`、`lakefile.toml`、`lake-manifest.json` 与原始版本逐字节一致；`Audit.lean` 的 SHA-256 仍为 `a5b23dbd2e19aba66953d744c0d2cc43a5511f9bce83e7bc94b6545d6185cf31`。
- v2 原始全检记录：`trusted-v2/runs/20261021-172727-93dffda8/result.json`，状态为 `VERIFIED`，所有执行阶段均退出 0、无超时。原始构建日志为成功完成 3716 jobs；原始 Audit 日志确认审计 1570 项项目声明，传递依赖仅允许 `propext`、`Classical.choice`、`Quot.sound`。
- 候选 `Char2Theta/` 源码静态搜索未发现 `sorry`、`admit`、自定义 `axiom` 或 `native_decide`。
- **最终 v3 全检：** 直接读取 `trusted-v3/runs/20261021-173706-7a848080/result.json` 及相邻原始日志，状态为 `VERIFIED`。静态导入覆盖、`lake build`、最终环境检查和原有 Audit 执行均退出 0、无超时；构建成功完成 3716 jobs；Audit 审计 1570 项声明，仅使用上述三种允许公理。最终环境检查覆盖 8 个项目模块及本轮 22 项明确目标。
- v3 的所有受保护文件和源码逐字节匹配冻结快照，所以契约检查无需重新解析变更的证明体；审查者另行计算全部契约文件 SHA-256，确认全部匹配。冻结 checker、Inspect 与 Audit 的哈希也全部匹配 `baseline.json`。该基线文件的 SHA-256 为 `9a933c3c2fbbf4ac9074fa58298eb308c92543747b3369951b047dfa572145fe`；冻结 `checker.py` 的 SHA-256 为 `4b2204c077dc971257b9b86e2a6e7ba479b2593fa60e60c79217b9732ce46758`。

## 实际交付与路径迁移复核

实际文件位于 `/Users/zheli/科研/AI4MATH/Char2Theta`。审查者独立计算全部 216 个契约文件的哈希，确认与 v3 及新建的 v4 均一致；数学源码和上述辅助文档的版本哈希没有变化。实际目录的 Lean 版本、mathlib HEAD 与干净依赖工作树亦已再次核对。

最初用临时目录绑定的 v3 基线检查实际路径，被 checker 的 root 绑定规则拒绝；该尝试发生在构建及公理检查之前，不是一次通过的验收。之后保留 v3，另建实际路径的 v4。审查者直接比较两个 `baseline.json`，确认**唯一不同字段是 `root`**；没有仅依赖 `root-transfer.json` 的成功声明。旧 v3 基线与临时目录版本逐字节一致，冻结工具也未变化。

实际路径的最终运行记录为：

`/Users/zheli/科研/AI4MATH/review/char2theta_metaplectic_commutant_20261021/trusted-v4/runs/20261021-174723-90aded71/result.json`。

已直接检查该 JSON 和原始 build/Audit 日志：状态为 `VERIFIED`；静态导入、构建、最终环境和 Audit 均退出 0，无超时，结果仍为 8 模块、22 目标、1570 项声明的传递公理审计。活动文件 `.harness/active.json` 指向此持久 v4。v4 基线 SHA-256：`66dab4c15d65334399fa8c7009d16a1bf702e049a13c20f072e512445e261b0c`。

最终验收文稿在 `/private/tmp/char2theta-metaplectic-final-20261021/FINAL_VALIDATION.md` 中接受复核；它将原样作为项目的 `docs/tasks/metaplectic-commutant/VALIDATION.md`。其中 v3、v4 的运行标识、模块数、目标数、公理审计数、路径迁移以及未完成范围均与原始证据相符。其 LSP 描述另有归档 `lsp-session.jsonl` 支持：最后两次从第 3225 行开始的诊断请求返回 `success=true`、`partial=false`、`timed_out=false`、`items=[]`、`failed_dependencies=[]`。该日志没有独立源码哈希绑定，因此仅用作编辑诊断的补充记录；最终版本证明结论仍由上述带文件契约的 v4 全检支持。

## 验证边界

本报告评估本轮增补及其必要上下文，没有重新逐条审查所有历史数学证明。工具链与依赖基于固定版本的 Lean/mathlib 信任基础；没有独立重建编译器。当前审查环境没有直接可调用的 Lean LSP 工具，机器证明证据采用固定工具链和外部冻结程序的原始执行记录。

未发现需要列为独立数学疑虑的未验证问题。已经明确缺失的二重核、规范提升及完整 Weil 表示属于 P1 范围缺口，不应表述为“待核实但可能已证明”。本报告的结论绑定上述源码哈希、实际交付目录和冻结运行记录；此后的源码变化需重新检查。
