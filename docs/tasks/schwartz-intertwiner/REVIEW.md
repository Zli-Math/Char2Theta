# 独立审查报告：Schwartz–Bruhat 作用与整数原像的格表示

审查日期：2026-10-28。审查者为未参与起草、隔离上下文启动的 reviewer；未递归委派，未修改候选源码，未读取作者聊天、过程总结、本轮 `STATUS.md` 或 `VERIFICATION.json`。本报告依据原始与候选文件、原文 PDF、固定 mathlib 和原始验证日志独立形成。

## 版本与范围

原始目录：`/private/tmp/char2theta-schwartz-20261028/original`。
候选目录：`/private/tmp/char2theta-schwartz-20261028/candidate`。

| 文件 | 原始 SHA-256 | 交付候选 SHA-256 |
|---|---|---|
| `Char2Theta/Section1/DyadicWeil.lean` | `b745368fd45405199c718134764857236bf558fff173b26432ea15b9610872df` | `4b971ec3101c4633fafced531566f5bffdef8bfa0275c6b89ad0304f0bd666a1` |
| `README.md` | `a7bf49a7a649b2dec2303b69217a3c46f59901c373bec90ef83090248e4a88fa` | `2c7a542c177b4b7275a6f98345175488f0ee369299d4c900fd3f1462b300f42d` |

原文 `docs/Char2Theta.pdf` SHA-256：`72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc`。已渲染并检查完整第 3、4 页，包括 §1.3、式 (1.2)、式 (2.1) 及格空间定义。工具链为 Lean `v4.32.0`；实际 mathlib HEAD 为 `81a5d257c8e410db227a6665ed08f64fea08e997`，与固定清单一致。工具链、依赖锁、入口与原有 `Audit.lean` 均未改变。

范围为新增模块导读和 `DyadicWeil.lean:4384–4762` 的 25 个公开声明（15 个定理、10 个定义），以及 README 的相关增改。已在整个模块的定义与依赖背景下检查：原 Schwartz–Bruhat 空间、`LocalLatticeSpace`、导子、Haar 测度、Schrödinger 公式、完整辛作用、实际交织群及标量核；未把已有 1708 个声明逐一重新作人工数学证明审查。其余既有 Lean 源文件与原始版本相同。

审查模式为只读 batch；数学正确性、原文对象和任务完整性为实质要求，mathlib 的上游风格要求仅作建议。当前工具环境未提供 Lean LSP 接口，独立检查使用项目根目录的 `lake env lean`，并在候选构建产物更新后运行。

## 总体结论

**本轮补充在其明确限定的范围内通过独立审查：未发现新增声明的确认数学错误、隐蔽新增数学假设、循环论证、导子或测度替换。构建、最终环境目标覆盖、公理审计及独立使用检查通过。**

**用户要求的完整 §1.3 尚未完成。** 当前得到的是实际酉交织群及其导出子群上的代数表示，以及这些群在整数辛群之上的实际原像的格表示。缺少二重覆盖核定理和相应识别，故不能把本轮成功等同于已经构造原文的 `Mp(W), ε, ωψ, τ_L`。README 已诚实说明该界限。

## 发现，按严重性排列

### P1 — 确认的整体交付缺口：完整 §1.3 尚未达到

- **位置：** `DyadicWeil.lean:4496–4499, 4735–4758`；`README.md:117, 119–121`；原文第 3 页 §1.3 中 `p:Mp(W)→Sp(W)`、`ε`、`ωψ(ε)=-I` 与 `τ_L` 的定义。
- **证据：** `derivedIntertwinerSchwartz` 的群为既有 `localIntertwinerDerived`；其定义仅作群限制。`integralDerivedIntertwinerGroup` 同样是该群的实际原像；尚未证明投影核恰有两个元素、指定非平凡核元，或将此群及其表示识别为原文二重覆盖与 Weil 表示。README 最后一行另明确 `K`-type 的不可约出现条件尚未形式化。
- **影响：** 本轮 15 个目标成立，仍不足以满足“完整完成 §1.3”的总任务。这是完成范围的确认缺口，不是已提交的新定理为假。
- **建议：** 继续证明原文正秩条件下的二重覆盖核与非平凡核元，完成 `ωψ`、`τ_L`、相应提升群及 `K`-type 条件的识别；在此之前保持未完成状态，不能用环境交织群或条件接口替代。
- **状态：** 未解决；候选文档已充分披露。

### P3 — 可选改善：一个辅助定理携带未使用的有限维假设

- **位置：** `DyadicWeil.lean:4673`，`heisenbergSymplecticAction_lattice`。
- **证据：** 实际构建输出 `unusedSectionVars`，指明 `[FiniteDimensional ℚ_[2] F]` 未在定理证明中使用；其前一个辅助定理 `symplecticAction_integral` 已通过 `omit` 消除此项。
- **影响：** 产生一条构建警告，并使辅助 API 的假设稍强于所需；对本任务本来就要求的有限扩张完全无影响，也没有向原始 §1.3 目标新增数学条件。
- **建议：** 可在适当的声明更新阶段补 `omit [FiniteDimensional ℚ_[2] F] in`，并重新建立相应冻结契约。无需为此改变当前证明对象。
- **状态：** 保留建议，不阻止本轮限定范围通过。

没有其他确认错误，也没有需假装为错误列出的未验证疑虑。

## 实质核对

1. **保持整个测试函数空间。** `localIntertwiner_test_exists` 建立保持测试函数像的子幺半群；上二次相位、Fourier 及 Fourier 逆属于其中，下剪切由共轭得到。调用既有完整辛群的上下剪切生成定理后，对任意交织对找到相同辛投影的保持者。二者的差由已证明的环境标量核定理识别为单位标量。因此结论适用于所有实际交织算子，不含指定生成元公式或额外稳定性假设。
2. **限制与表示律。** 使用 mathlib `LinearEquiv.ofInjective` 和 `LinearMap.codRestrict` 沿既有 `schwartzToL2` 限制；该嵌入单射，避免将 L² 的几乎处处相等误当作任意函数逐点相等。单位、乘法、忠实性、标量、Fourier、任意二次型相位及 Schrödinger 协变均由原 L² 作用传回。群限制是 mathlib `Representation.comp`，不假设导出群的覆盖度数。
3. **导子与固定向量。** 原条件为 `∀x∈𝒪, ψ(ax)=1` 的消去子等于 `4𝒪`，没有改成 `ker ψ=4𝒪`。对标签 `(2u,2v)`、中心零，原式 (2.1) 的相位变为 `ψ(4u·(z-v))`，在支持 `z∈𝒪ⁿ` 上等于 1；平移恰为 `z-2v`。逆向分别取 `v=0` 与 `u=0`，利用既有消去子定理恢复支持与平移条件。文档正确说明这些零中心元素未被当作一个子群。
4. **全部整数原像的稳定性。** `symplecticAction_integral` 验证逐项嵌入与实际矩阵作用相容；整数辛矩阵保持 `2L` 且固定中心坐标。稳定性证明使用整数辛逆元的作用和完整 Schrödinger 协变，不依赖未证明的整数群生成定理。群由 `range.comap` 定义，实际覆盖了所有整数辛矩阵的交织原像。
5. **记号与归一化。** 新增 `ι` 始终为原 `schwartzToL2 (latticeFourierHaar F n)`，`S` 为原 Schwartz–Bruhat 空间；`LocalLatticeSpace` 未重定义。原正号 Fourier 核 `ψ(2x·y)`、不含 `1/2` 的 Heisenberg cocycle 及负平移 Schrödinger 公式均保持。新增结果允许 `n=0` 是这些结果自身的有效推广；原文未来二重覆盖识别应保留其 `n≥1` 范围。
6. **复用与可读性。** 没有增加 Lean 导入或重写基础表示/子表示结构；复用 `Subrepresentation.toRepresentation`、`Subgroup.comap`、已有 Fourier、剪切与标量核结果。两个新小节结构清楚，关键完整性步骤有说明；相容性定理分别面向不同空间，有独立用途，未发现应删除的实质重复。固定 mathlib 的相关基础 API 已核对；未声称穷尽所有可选简化。

## 验证证据

外部原始验证目录：`/private/tmp/char2theta-schwartz-20261028/trusted-v4/runs/20261028-121552-14fc1108/`。

- `02-build.log`：`lake build` 完成 3719 项任务；仅有上面的未使用变量警告。
- `03-inspect-environment.log`：实际最终环境包含任务清单的全部 15 个 theorem，模块为 `Char2Theta.Section1.DyadicWeil`。已解析原始记录并核对名称与数量。
- `04-audit.log`：1708 个项目声明（含私有及生成声明）的公理仅允许 `propext`、`Classical.choice`、`Quot.sound`。
- 外部检查器 `result.json` 的五个阶段均 `exit_code=0` 且未超时。该项为对外部冻结检查器原始输出的核对，不以候选文档自报成功为依据。
- 独立源码扫描未发现 `sorry`、`admit`、`native_decide`、自定义 `axiom` 或 `unsafe` 声明。
- 独立文件 `/private/tmp/char2theta-schwartz-20261028/reviewer/ReviewChecks.lean` 导入候选 `Char2Theta`，打印 25 个新增声明的实际类型和公理；每项仅依赖上述三个标准公理，没有额外稳定性、生成性或核阶数假设。相应日志为同目录 `review-checks.log`，最终命令退出 0，无错误或警告。
- 独立使用检查证明：整个测试空间上逆元确实给逆算子；格表示经嵌入后等于实际 L² 算子；环境整数原像中的负单位标量恰作用为负恒等；实际导出限制保持忠实。没有将负单位标量属于实际导出群作为已证明结论。

独立使用检查初稿的一处负标量化简未成功，修正 reviewer 临时文件中所用的化简方式后全部通过；此过程没有修改候选源码。

## 修改后的复核与验证界限

审查期间提出 README 第 5 行的“本轮证明导出投影满射”属于旧阶段描述。作者已更正为本轮测试函数作用及整数原像格表示；reviewer 重新比对该行与完整覆盖表，确认文档与交付内容一致，报告记录的是更正后的 README 哈希。

未证明、亦未验收为已完成的部分为 P1 所列内容；不保证未来二重覆盖构造或规范提升识别自动从当前 API 得到。没有重建 Lean/mathlib 的可信内核，也没有逐一人工审查所有既有证明。核对的 PDF 为所列固定文件，未外查其参考文献中的 metaplectic 识别结论。独立检查仅产生 reviewer 临时文件与本报告，未执行提交或推送。

## 实际交付目录的最终复核

实际交付目录为 `/Users/zheli/科研/AI4MATH/Char2Theta`。本节复核在实际目录最终验证完成后执行，仍仅依据源文件、冻结快照和原始运行证据。独立逐字节比较确认：实际目录与上文已审候选的全部 Lean 源文件、README、`Audit.lean`、工具链、`lakefile.toml`、依赖锁、任务清单及原文 PDF 一致。上文候选 SHA-256 因而也标识实际交付版本；README 的已修正文本没有再次改变。

### 冻结目标、陈述与定义契约

比较 `/private/tmp/char2theta-schwartz-20261028/trusted-v4/baseline.json` 与实际目录外的 `/Users/zheli/科研/AI4MATH/review/char2theta_schwartz_intertwiner_20261028/trusted-final/baseline.json`，得到：

- `schema`、完整 `task`、8 个交付源文件清单、15 个目标的名称/模块/种类/序列化类型，以及 3 个可信检查文件的哈希全部一致。
- 216 个文件契约中，215 个完全相同。唯一不同是 `DyadicWeil.lean` 的冻结全文哈希：早期候选基线为 `5b6dfb7b7b81d96cab2a083ac05b3158e5dcb3ed214b4e54b719a01076675d04`，实际交付基线为已审最终文件的 `4b971ec3101c4633fafced531566f5bffdef8bfa0275c6b89ad0304f0bd666a1`。指定可编辑证明名单完全一致；屏蔽这些证明体后的 `skeleton_sha256` 同为 `21df46a54ee3f8a58b923cd243aa3a3af4d35a1af5dd3c430d472f5f9801d3da`。
- 已直接比较两份冻结的 `source/Char2Theta/Section1/DyadicWeil.lean`：差异限于 `localIntertwiner_test_exists` 内删除重复 `maxHeartbeats` 选项和相应缩进、补全 `localIntertwiner_lattice_stable` 的证明，以及将 `integralDerivedIntertwinerLatticeRepresentation_apply` 的占位换成 `rfl`。这些均位于指定证明体内；没有改变定义、陈述、周围上下文或新增假设。早期快照中的占位不在交付源码中。
- `root` 改为实际交付路径，与快照迁移相符；没有把路径变化误当作数学契约变化。已核对冻结 checker 的实现：完全相同的全文哈希可直接通过契约检查，只有文件变动才调用屏蔽证明体的语法检查，因此最终运行不再产生 `inspect-commands` 子进程记录符合实现。
- 已自行重新计算实际目录全部 216 个契约文件的 SHA-256，均与 `trusted-final` 基线一致；3 个实际可信检查文件也均匹配记录。活动基线 `.harness/active.json` 指向本轮 `trusted-final`。

### 最终运行与独立导入

原始完整运行目录为 `/Users/zheli/科研/AI4MATH/review/char2theta_schwartz_intertwiner_20261028/trusted-final/runs/20261028-124052-e980e661/`。

- `result.json` 指向实际交付 root 和本轮 `trusted-final`，状态 `VERIFIED`；imports、build、environment、audit 的实际子进程均退出 0、无超时，`error=null`。冻结 checker 中 `VERIFIED` 仅在全阶段检查完成并再次确认输入文件未改变后生成。
- `01-build.log`：3719 项构建成功；已有编译项由 Lake 回放，保留上文同一条未使用有限维假设警告。此轮不是全部依赖的清缓存重建。
- `02-inspect-environment.log`：记录与候选完整运行的环境记录完全相同；全部 15 个最终目标的类型逐项匹配两份冻结基线。
- `03-audit.log`：再次审计实际项目 1708 个声明，仅允许三个标准公理。
- reviewer 从实际交付根目录重新执行相同 `ReviewChecks.lean`，命令退出 0、无错误或警告。25 个声明的类型/公理及 4 个独立使用检查再次通过；实际日志 `/private/tmp/char2theta-schwartz-20261028/reviewer/review-checks-actual.log` 与候选独立日志逐字节相同，SHA-256 为 `dececb2569c0915033a8ba72dfcd588797b43ecba42228a4976c95a6f4574fc2`。

**最终结论保持不变：实际交付版本的本轮限定补充通过独立复核；P1 的完整 §1.3 范围缺口仍未解决，P3 为可选改善。** 这一结论已涵盖实际安装、冻结契约、最终编译环境与公理检查；没有把通过项目检查等同于原文所有尚未形式化内容已经完成。
