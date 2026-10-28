# §1.3 导出交织群阶段独立审查

## 版本、范围与结论

审查日期：2026-10-21。原始版本为外部 `original` 快照，候选为
`char2theta-metaplectic-20261021/candidate`；数学源码
`Char2Theta/Section1/DyadicWeil.lean` 的 SHA-256 为
`c06973018e875e399e5b1aaa6b3a7db975969a3fb1177614c8264bcf0d110a52`。
冻结任务为 `metaplectic-derived-roots-20261021`，外部基线为 `trusted-v1`。
原文 PDF 的 SHA-256 为
`72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc`。
其他受审文件版本及最后看板改动分别记录在
`independent-evidence/independent-result.json`、`independent-evidence/final-doc-check.json`。

**结论：本阶段新增内容通过独立审查；没有发现需要修复的确认错误。
用户要求的 metaplectic 二重覆盖及全部规范提升尚未完成。**
该结论覆盖新增的 29 个冻结目标、相关既有数学上下文、README 的新增陈述、
任务 PLAN、任务清单和最终看板，不表示整篇原文已经形式化。

审查者未参与起草，使用隔离上下文，没有读取原聊天、聊天摘要、作者过程日志、
自评或既往审查报告，也没有继续委派。先完成独立数学读审和自编语义检查，
随后另外阅读并编译作者最终提供的 `Checks.lean`。没有修改数学源码。
按项目 `char2theta-proof` skill 执行只读审查；mathlib 风格层为 advisory
（项目检测为 `other-lean`，上游贡献意图为 `unknown`，来源 `default`）。
本审查没有直接挂载 Lean LSP 工具，使用 `rg`、源码阅读与 `lake env lean` 验证。

## 数学与原文核对

| 位置 | 核对结果 |
| --- | --- |
| `DyadicWeil.lean:2321`–`2356` | 交织群确为 `K F n × unitary (LocalL2 F n →L[ℂ] LocalL2 F n)` 的子群。条件是完整 Schrödinger 协变等式，投影保留原辛矩阵群，算子是实际有界酉算子；没有以投影像代替全群，也没有加入满射或核大小假设。 |
| `DyadicWeil.lean:2359`–`2415` | Fourier、线性换元与任意二次型相位由原协变定理给出交织对。下相位为 `F⁻¹ U(Q) F`，投影是 `(x,y) ↦ (x,y−B_Q x)`；负号与后续 `x₋(−1)` 根词一致。 |
| `DyadicWeil.lean:2418`–`2475` | 单位圆标量同态单射且居中。单射性使用实际非零格 delta 向量，没有假设 L² 非零。这里证明的是标量进入环境核，尚未证明环境核只有标量。 |
| `DyadicWeil.lean:2487`–`2564` | 伸缩给出 `D_a U(Q)=U(a²Q)D_a`。取 `a=2` 和 `Q/3`，交换子恰为 `U(Q)`，因为 `(4−1)/3=1`；有限扩张 `F/ℚ₂` 确保所用分母非零。不要求二次型非退化。下相位由 mathlib 导出子群的正规性进入同一子群。 |
| `DyadicWeil.lean:2567`–`2674` | 上相位形成以二次型加法群为源的实际群同态。标准型 `q=∑xᵢ²` 的词 `U(q)N(q)U(q)` 同时作用于全部对角根，其投影为 `(x,y)↦(y,−x)`，算子为 `γ(q)F`。证明使用既有三次、四次关系及偶相位与反射交换，保留了原 Gaussian 指数。 |

原文 PDF 第 3 页的 `n≥1`、导子式 (1.2)，以及第 4 页的无 `1/2`
Heisenberg cocycle、正 Fourier 核 `ψ(2x·y)`、长根相位 `ψ(tyᵢ²)` 和上短根
相位 `ψ(2tyᵢyⱼ)` 均与本轮构造相容。`quadraticPolarMap` 使用二次型的
associated 双线性型，故标准型的极化映射是恒等；没有遗漏或增添因子 2。

[Takeda–Wood §1.3](https://arxiv.org/html/1506.05445#S1.SS3) 从全体可逆
Schrödinger 交织子的扩张出发，并借助 Weil 定理识别导出群为二重覆盖。
本项目使用 L² 酉交织对，尚未证明这两个模型的比较。参考中的规范 Weyl 提升
使用正负根词；本轮标准词的符号与该公式相容，但这尚不是原文全部规范提升的识别。

新增内容复用 mathlib 的 `Subgroup`、`commutator`、正规子群共轭、酉群和已有
二次型接口，没有重定义这些基础结构。新节的记号、假设和英文定理说明与相邻源码
一致；未发现会影响理解或严谨性的冗余。

## 发现与完成边界

**确认错误（P0–P3）：无。** 没有需要修复后复验的数学或任务陈述错误。
没有提出仅凭风格偏好的可选改动，也没有发现需要单列的未验证可疑定理。

以下是明确未交付的总目标，不应计入本阶段完成：

- 导出群投影到全辛群的满射性、核恰含两个元素，以及非平凡核元作用为 `−Id`。
- 与原文 metaplectic 模型的比较及其拓扑覆盖性质。
- 全部根、一般参数 Weyl 词和环面规范提升的识别。当前证明的上二次相位及下共轭
  不等于已经完成全部根群；当前 Weyl 词是标准的全坐标词。
- 原文的完整 Weil 表示及 `τ_L`，以及所需的单位根阶数、Hilbert 符号等进一步关系。

README 第 3、114–115、179 行、PLAN 第 12–14、31–32、48–51 行及任务清单
均保留这些限制。最终看板只把 `metaplectic-derived-roots` 置为 `proved`，
`metaplectic-cover` 仍为 `in_progress`，与实际交付一致。
新增构造允许 `n=0`，但不对该边界声称原文的二重覆盖；独立检查证明零维标准词为单位元。

## 独立机械验证

审查使用新建目录，从候选复制源码，**没有复制或链接项目 `.lake/build`**；
仅复用锁定依赖的 `.lake/packages`。Mathlib HEAD 为
`81a5d257c8e410db227a6665ed08f64fea08e997`，工作树无修改；Lean 为 4.32.0。
复制外部状态时只重绑定 `baseline.root`，其余 JSON 字段保持相同，并逐字节核对
`checker.py`、`Inspect.lean`、`Audit.lean`。三者的 SHA-256 记录在独立结果 JSON。

先执行独立 `lake build`，随后直接调用复制的冻结 checker，全阶段结果为
`VERIFIED`：

| 项目 | 结果与证据 |
| --- | --- |
| 从源码构建 | 通过，3713 jobs；`independent-evidence/bootstrap-build.log`。 |
| 冻结定义与陈述契约 | 通过；只允许的 theorem 证明体有变化，受保护内容一致。 |
| 静态导入覆盖 | 8 个项目模块通过。 |
| 最终环境及目标类型 | 29 个目标全部通过，与冻结类型一致。 |
| 原有公理审计 | 1472 个项目声明通过，包含私有和生成声明；只允许 `propext`、`Classical.choice`、`Quot.sound`。没有 `sorryAx`、自定义公理或其他额外公理。 |
| 自编语义与边界检查 | `IndependentChecks.lean` 编译通过，其命名空间内 9 个声明的传递公理审计通过。 |
| 作者最终补充实例 | `Checks.lean` 在独立目录编译通过；记录在 `independent-evidence/supplemental-check.log`。 |

独立语义检查分别证明下根的完整 Heisenberg 作用（含中心坐标）、长根相位接口、
短根的因子 2、环境核中存在平方不为 1 的标量元素，以及 `n=0` 的标准词为 1。
这些检查不假设二重核或满射性，也不把实际环境群误认为二重覆盖。

初次直接对无项目编译产物的目录运行冻结 checker，在 `inspect-commands` 导入阶段
报 `unknown module prefix 'Char2Theta'`。这是该冻结检查器的冷启动前置条件，
没有据此跳过检查或更换检查器；保留 `cold-start.log` 和 `cold-start-result.json`。
随后先独立构建，再完整验收成功。交付的复现脚本使用这一顺序，并已在第二个全新目录
实际完整运行通过，三个步骤的退出码均为 0。

完整摘要、结果 JSON 和逐阶段日志位于 `independent-evidence/`；较大的两个 inspector
日志以 `.gz` 保存。复现命令如下，输出目录须不存在：

```bash
python3 docs/tasks/metaplectic-derived/independent-check.py \
  --source /absolute/path/to/Char2Theta \
  --trusted /absolute/path/to/frozen-state \
  --output /private/tmp/new-independent-review
```

## 最终状态复核与验证限制

完整独立运行后的变动仅为看板子任务状态和父任务进度文字；逐叶比较已保存到
`independent-evidence/final-doc-check.json`，其余记录的源码、README、PLAN、冻结任务
和配置哈希未变。安装用 `delivery-state-v1` 与 `trusted-v1` 的 220 个非运行文件
逐项比较通过：只有基线中的项目路径改为实际安装目录，其他字段和文件字节一致。
该项记录见 `independent-evidence/delivery-state-check.json`。

最终 `DELIVERY.sha256.json` 的 SHA-256 为
`41f9d9b6f809ae8a13224075219cbdbdf82043c15c8b3e7c8ab61460692418f7`。
清单内 296 个文件已逐项核对哈希及清单覆盖，全部一致。清单明确排除自身、本报告及
本地构建／状态／Git 数据；本报告在清单生成后定稿，没有再改动清单所列文件。

本审查依赖固定 Lean 内核及已缓存的依赖编译产物，没有从零重建 Mathlib。
冻结契约与公理检查不能替代数学语义审查，也不构成针对恶意元程序或同账号改写可信
状态的安全沙箱。没有验证作者的过程性陈述或 LSP 操作记录，没有证明计划中列出的
缺失总目标；尤其没有验证未来拓扑选择与二重覆盖的连续性。最终结论限于上述已交付阶段。
