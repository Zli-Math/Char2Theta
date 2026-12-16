# 独立审查：实际 Weil 群、Pfister 算术及覆盖拓扑

审查日期：2026-11-07。阶段：实际交付版本最终复核完成。

## 版本与范围

实际交付目录：`/Users/zheli/科研/AI4MATH/Char2Theta`。
长期外部归档：`/Users/zheli/科研/AI4MATH/review/char2theta_global_review_20261107`
（下文简称“外部归档”），原始文件在其 `original/`，可信执行器在 `trusted-delivery/`。
临时审查目录为 `/private/tmp/char2theta-global-review-20261107`，不作为长期证据路径。
以下 SHA 均为 SHA-256；除明确标为“首次候选”的历史发现外，行号以实际交付版为准。
最终复核逐字节确认下列四个主审模块、README 与覆盖表和已复核候选完全相同。

| 文件 | 原始 SHA-256 | 最终交付 SHA-256 |
|---|---|---|
| `Char2Theta/Section1/DyadicWeil.lean` | `4b971ec3101c4633fafced531566f5bffdef8bfa0275c6b89ad0304f0bd666a1` | `5e9c099948eeba1926bf9e39c8d29ed70d95f844dcf6bdab51e89ac7b46ea484` |
| `Char2Theta/Section1/DyadicPfister.lean` | `1bb90562650a7d6ff92397712003334246fcfada27aad261c58598f2500db196` | `1bb90562650a7d6ff92397712003334246fcfada27aad261c58598f2500db196` |
| `Char2Theta/Section1/DyadicMetaplectic.lean` | `2ef587b64a3e2bd07f5d4a390ab7cc3221b28a98d64520cf8fd89eadad146581` | `01bd8ab7382103a6b9344caf4a5d8edf1a604f07c4259a9f352257c161efe7c6` |
| `Char2Theta/Section1/DyadicTopology.lean` | `142df8194979d92222279a37b9956ee36215789d7268be0c98dd9b4538e87935` | `747fa8206dd856e7408914dae98899bbfa215604d3c30924c7a386bc2ba209dd` |
| `README.md` | `22c95c0b0b07f8590c713cfdc168f1ab6836a5e849e3d903e27dc2d6e442aaff` | `d8b41b437998b0d9321b9e19451bccf8fbb1c61a22fc7f19fc26a9af0358a5f7` |
| `docs/tasks/global-review/COVERAGE.md` | 本轮新增 | `54c3c0f846a1a2c5580e79e5508e9fc43343a72380e82dbd6c608fd5d7f44f1b` |

原文为交付项目 `docs/Char2Theta.pdf`，SHA-256
`72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc`。
核对了 PDF 第 3 页 §1.3 与第 4 页式 (2.1)–(2.3) 的完整页面图和提取文本。
主审上述四个 Lean 模块及 README/COVERAGE 中相应陈述；向前追踪
`DyadicLatticeModel` 的辛群、函数空间、同余、光滑和 genuine 定义。
第二章根提升的全套证明、不可约性证明、其他章节不属于本报告的独立主审范围。

## 方法与整体结论

本 reviewer 未参与修改，未编辑候选或交付源码，未读取其他评审或作者自评，未再次委派。
按照项目 `AGENTS.md`、`char2theta-proof` 的只读审查约束，比较原始与候选差异，
逐项检查数学对象、量词、假设、目标空间及关键证明连接，而非仅核对名称。
PDF 使用完整相关页面交叉检查；检查了投影满射、L² 中心化子、平方特征、负缺陷、
局部截面、覆盖纤维及格限制的实质性证明。

**整体结论：所检查的数学对象与原文约定相符，未发现已确认的数学陈述替换、
额外算术假设或以条件接口冒充最终结论的问题。首次发现的旧进度说明及复核发现的
证明模块归属说明均已修复；当前主审范围没有未解决的确认问题。**
本轮四个模块中的差异只涉及导入与说明，`DyadicPfister` 完全未变。
这不代表所有约八千行证明均经逐行重建。最终复核已读取外部完整验收结果、
各阶段日志及交付版本指纹，并独立重算文件契约和最终环境与基线的一致性；
这些机械证据另列于下文，不代替上述人工语义审查。
本 reviewer 未使用候选陈旧 olean，也未重复启动构建。停止的旧 baseline-02 不作为
成功证据，任务 registry 中的 `verified` 也不单独作为依据。当前主审范围的确认问题
全部关闭，交付版本的完整外部检查具有正常完成的独立日志支持。

## 确认问题

### P3 — 旧进度说明（已修复）

首次候选的位置与证据（以下旧文仅保留为发现历史）：

| 首次候选位置 | 首次候选旧表述 | 对应已存在的证据 |
|---|---|---|
| `DyadicWeil.lean:2489` | `pending the twofold-kernel and surjectivity theorems` | 同文件 `derivedIntertwinerProjection_surjective`（2967）；`DyadicMetaplectic.lean:1141` 的精确核定理 |
| `DyadicWeil.lean:3194` | `Exact remaining kernel problem` | 核交刻画仍正确，但该问题已由 `DyadicMetaplectic` 的平方特征和精确核链完成；不应继续称其为剩余问题 |
| `DyadicWeil.lean:4240` | `still-needed arithmetic conclusions` | `DyadicPfister.lean:969` 和 1019 已分别证明 Pfister 平方公式及秩一平方指数乘法性 |
| `DyadicWeil.lean:4745` | `Identifying this group with the notes' K̃ still requires the twofold-kernel theorem` | `DyadicTopology.lean:880` 和 970 将同一积分导出原像及表示直接用作 `metaplecticK` 与 `tauL`，其前置核定理已证明 |

影响：首次候选的源码 API 说明给出过去阶段的未完成状态，与本次更新的文件导读
（`DyadicWeil.lean:37–52`）、README 122–131 行及覆盖表不一致，读者难以确定
哪项工作实际尚缺。问题不影响数学定义或证明本身。

建议：将这些进度措辞改成静态数学说明，或明确指向现有证明所在模块。
例如导出群的定义说明可写为“实际交织群的导出子群；满射性在下文证明，
精确核见 `DyadicMetaplectic`”。Pfister 等价式仍应说明它自身只是归约，
但补充最终算术结论已在 `DyadicPfister` 证明。

复核处理：当前 `DyadicWeil.lean:2490`、3195、4241、4746 已分别改为当前构造、
静态核交刻画及准确的模块引用。相邻定义和定理证明未变，Pfister 等价式仍明确是
归约而非单独完成算术结论。原建议澄清的两处上下文现位于 3585、4388–4389，
亦已明确引用 `DyadicMetaplectic`。四处确认问题全部关闭。

### P3 — 覆盖表的满射性证明模块归属不准确（复核发现，已修复）

位置：`docs/tasks/global-review/COVERAGE.md:20`。修正前该行称 `DyadicMetaplectic`
证明原导出投影满射，但实际 `derivedIntertwinerProjection_surjective` 在
`DyadicWeil.lean:2968`；`DyadicMetaplectic.lean:1141` 负责正秩精确核。
影响仅是原文映射的导航准确性，不构成数学缺口。建议将满射性归属移至
`DyadicWeil`，将 `DyadicMetaplectic` 的说明保留为正秩精确二符号核。

复核处理：当前第 20 行已按实际证明位置修正。相邻的表示、格、正秩与拓扑限制
均保留；该发现关闭。覆盖表当前 SHA 已更新于版本表。

## 可选改善

- 首次报告的新增长行问题已修正：`DyadicWeil.lean:2319–2322` 已换行，
  保留同一投影、导出群与 Gaussian 标量含义，没有删除必要的限定。
- README 的逐项覆盖表与后面的算子约定说明有重复，但后者提供精确公式、
  几乎处处语义及归一化限制，具有独立用途。未发现足够证据支持为了精简而删除
  这些数学条件或无下游调用的终点定理。没有建议全面 proof golf 或额外重构。

## 修订范围与新增覆盖限制

本次独立复核了修正注释的前后定义与既有证明位置；数学声明和证明体仍未改变。
`COVERAGE.md:43` 对整个 `K̃(4)` 固定向量为零，以及 56 行对偶分歧时 `P_J`
交换，均改为明确“尚未另行包装”的范围说明，没有将辅助结论声称为新增终点。
这些第二、三章结果不属于本报告的独立主审；本次只检查其表述边界与本报告已核查
的 genuine/覆盖核约定不冲突，未据此扩大数学通过范围。

## 实质性核查记录

| 核查项 | 证据及结论 |
|---|---|
| 实际群与满射目标 | `DyadicWeil:2338–2359` 定义所有实际辛矩阵与完整 L² 酉算子的协变对；`2491–2496` 取其实际导出子群和原投影。`2550–2579` 以伸缩交换子及正规性建立上下相位提升；`2968–2990` 由对称上下剪切生成整个 `K F n` 推出满射。余域不是投影像，生成性不是最终定理新增假设。 |
| 两类投影核 | `DyadicWeil:3499–3534` 由紧支撑积分的秩一分解与稠密性得完整 L² 有界中心化子的标量性；`3537–3574` 将环境核识别为单位圆。`DyadicMetaplectic:860–920` 从具体 Bruhat 平方公式构造平方特征，再限制导出核为两符号；并没有直接假设二阶核。 |
| 非平凡符号 | `DyadicPfister:525–579` 从特征二剩余域二元 Gauss 和及局部 Gaussian 值得到实际秩一负缺陷；`DyadicMetaplectic:1003–1094` 将它放入同一实际导出群。`1116–1163` 建立负元、非平凡性、精确核及在完整 L² 上的负恒等作用。`0<n` 只在构造非平凡坐标和精确二元素核处出现，与原文 `n≥1` 相符。 |
| Pfister 基础设施 | `DyadicPfister:27–75` 使用有限域 Chevalley–Warning 控制各向异性维数；`763` 的局部界、`903–961` 的表示 −1 以及 `969–1025` 的四元数换元接到原 Gaussian 指数。最终 Pfister 平方公式与平方特征不带各向异性、非分歧或 Hilbert 符号公式假设。部分通用引理的各向异性前提是证明内分情况使用，未被带入最终 dyadic 结论。 |
| 覆盖拓扑及光滑性 | `DyadicTopology:30–88` 定义并证明投影与离散测试向量轨道诱导的 Hausdorff 群拓扑；`383–401` 证明导出群等于平方特征核。`536–606` 用固定中心标量和局部恒定平方特征构造实际局部截面，`609–661` 给出开投影及覆盖，`664–676` 证明每个纤维恰有两元素。`679–695` 是整个 Schwartz–Bruhat 空间的光滑 genuine 作用。其结论均显式使用该拓扑，没有把算子范数子空间拓扑当作覆盖拓扑。README 133 行和覆盖表正确保留此限制。 |
| 表示空间与格限制 | `LocalL2` 是 `Lp ℂ 2 μ`；`SchwartzBruhat` 是局部常值紧支撑函数，`latticeSubmodule` 的条件确为支撑于 `𝒪ⁿ` 且对所有 `2𝒪ⁿ` 平移不变。`DyadicWeil:4406–4461` 在全部交织对上证明测试函数稳定；`4589–4638` 的固定向量刻画及 `4693–4756` 的协变证明给出整个积分原像的格稳定性。`DyadicTopology:970–1019` 的 `tauL`、包含、光滑与 genuine 性沿用该实际限制，没有更换成有限模型上的任意表示。 |
| 辛群、积分与同余 | `DyadicLatticeModel:40–103` 连接原配对与 mathlib 的完整辛群，原配对矩阵为 `-J`，保持条件相同。`Klevel` 使用有理整数理想，`Kuniformizer` 使用均匀化元理想；`DyadicTopology:880–915` 取实际嵌入后的原像并证明剩余域相容。未混淆 `2𝒪` 与 `ϖ𝒪`。 |
| 符号与 Haar 因子 | `DyadicWeil:1493–1505` 逐字实现式 (2.1) 的 `ψ(t+2x·z−x·y)f(z−y)`，中心 cocycle 为完整配对。`425–463` 的拉回因子为正的 `√δ(e)`，`443–452` 验证换元方向。`782–785` 的下相位是 `𝓕⁻¹ M_Q 𝓕`，`2953–2965` 表明正下块需负二次型。`1229–1239` 的 Gaussian 因子保留极化映射的 Haar 模量，`2600–2675` 的标准 Weyl 根词实际作用为 `γ(∑xᵢ²)𝓕`，没有丢弃原文提醒的标量。 |
| 原文接口与量词 | `DyadicTopology:865–891` 的 `Mp`、`omegaPsi`、`metaplecticK` 等均是原群／原作用的别名或实际原像。`1030–1032` 的 `IsKType` 同时要求紧性、不可约性与单射交织出现；其后条件性出现定理没有被描述为自动不可约性证明。README 将 `tauL` 的不可约性明确归于第二章另一个定理。 |

## 最终交付及机械证据复核

最终外部运行：
`/Users/zheli/科研/AI4MATH/review/char2theta_global_review_20261107/trusted-delivery/runs/20261107-063052-d5188183/`。
其 `result.json` 状态为 `VERIFIED`、`error = null`，root 明确是实际交付项目。
四个子进程阶段均 `exit_code = 0`、`timed_out = false`，不是单阶段通过。

| 检查 | 独立读取／重算的结果 |
|---|---|
| 可信基线及文件契约 | 读取 `trusted-delivery/baseline.json`；独立计算全部 231 项契约文件的 SHA，零缺失、零差异。`checker.py`、`Inspect.lean`、`Audit.lean` 与可信基线哈希及归档原始文件均一致。核查执行器 `check` 流程确认 `VERIFIED` 只在 `all` 阶段、契约／静态覆盖／构建／环境／审计及执行后不变检查完成后产生。 |
| 静态与导入 | `00-inspect-imports.log` 覆盖根文件及 15 个数学模块；实际 source manifest 的全部 16 项哈希与交付文件一致。 |
| 构建 | `01-build.log` 最后为 `Build completed successfully (3820 jobs)`。交付检查复用已构建产物，不能称为全依赖冷构建。外部 `baseline-03/runs/20261107-053342-87943d95/01-build.log` 明确记录四个主审模块及后续依赖重新 `Built`；该次是 `BASELINE_CREATED`，本身不冒充完整验收。随后的 `baseline-03/runs/20261107-062747-71819234/result.json` 与实际交付运行均为完整 `VERIFIED`。 |
| 最终环境 | 解析完整 `02-inspect-environment.log`，独立逐项比较其 1437 个目标与基线的名称、模块、种类及序列化类型：零缺失、零差异。环境包含全部 16 个项目模块（含根）。 |
| 公理审计 | `03-audit.log` 确认审计 2631 个项目声明，包含私有和自动生成声明，仅允许 `propext`、`Classical.choice`、`Quot.sound`。交付 `Audit.lean` 与原始文件字节相同；没有以修改审计文件取得成功。 |
| 保留与精简证据 | `evidence/type-comparison.json` 记录保留 1437 项目标，其中 1399 项类型字节一致，38 项只差 binder 名，其他类型差异为空；删除列表为 12 项。`evidence/code-token-comparison.json` 中四个主审模块的数学命令／证明 token 完全一致，无删除。这里如实使用外部比对记录；本 reviewer 没有重新实现它的全项目 token 正规化算法。 |
| 固定工具链 | 实际 `lean-toolchain` 是 `leanprover/lean4:v4.32.0`，mathlib checkout HEAD 是 `81a5d257c8e410db227a6665ed08f64fea08e997`。工具链文件、依赖锁及 Audit 与归档原始文件一致。 |

项目 `docs/tasks/global-review/VERIFICATION.json` 的 source manifest 及最终运行结果
SHA 均与独立重算相符。关键证据指纹如下；路径除特别说明外相对长期外部归档：

| 证据 | SHA-256 |
|---|---|
| `trusted-delivery/baseline.json` | `fc4b8ca40ba687a01a972e933a763dc1a0820f45ed9d32aa8271a22f0f707a4a` |
| 最终运行 `result.json` | `45173942650e0f85572e2c0c71c680514585efd592d094a58d6d4c6fbad6dcb2` |
| 交付项目 `docs/tasks/global-review/VERIFICATION.json` | `1aaadadc8fda80d673ccff190d1bf111e3843ebe4f5c972016da2e86ebd0a20a` |
| `evidence/type-comparison.json` | `f103beb67e8631172f1cdde8bf366fe8ff84637e2b47a8b4c00b937b1015fde5` |
| `evidence/code-token-comparison.json` | `753f74ec140e980c8bb4a0085ac613a09ce2b256eb0481c2116f5a4ba174a7dc` |
| `evidence/final-build-warnings.json` | `2ad5264a32c23a99de82c0345004d290067308c56aab07ca2f2d6b4a8a82ebea` |
| `lsp.jsonl` | `c6d98a78ef937195ed8e400201efa8abe9c50f84504dee94df64d9a842bb9da9` |

### 保留的提示与 LSP 限制

最终构建有 **13 条 linter 提示**。独立将 `evidence/final-build-warnings.json`
与 `evidence/original-build-warnings.json` 比较，去除源码行列号后 13 条文字均能
在原始记录匹配。主审文件中的两条分别为 `DyadicWeil.lean:4671` 的
`heisenbergSymplecticAction_lattice` 和 `DyadicTopology.lean:185` 的
`symplecticBigCell_coordinates_continuous` 自动包含未用的
`[FiniteDimensional ℚ_[2] F]`；其余在 `CanonicalRoots`，是同类参数提示或 tactic
写法提示。这些不是证明错误；没有为了消除提示改变定理假设或关闭 linter。

长期 LSP 记录实际位于外部归档根的 `lsp.jsonl`，不是 `evidence/lsp.jsonl`。
两个请求分别针对 `DyadicLatticeModel.lean` 和根 `Char2Theta.lean`，结果均为
`partial = false`、`success = true`、无诊断项、无失败依赖、未超时。这只证明
所记录请求完成，不声称 LSP 单独重新检查了每个主审文件。
`evidence/lsp-stderr.log` 确实保留 Python 异步子进程析构时的
`RuntimeError: Event loop is closed`；它出现在退出清理流程，不是 Lean 的数学
诊断。项目验证记录的 shutdown exit code 为 0；本 reviewer 没有重新执行 LSP
来复现清理异常。完整源码验收依靠上述 build、环境核查和 Audit，而非忽略该警告。

## 验证限制与未验证事项

- 人工语义结论限于列出的对象、假设与关键证明链；最终机械验收已按上节核查真实
  日志及版本指纹。本 reviewer 没有独立重跑整套 Lean 构建、公理审计或另行证明
  checker 实现正确性；也没有以未完成构建的 olean 代替验证。
- 本轮未独立重建所有分析引理，也未重新执行数值示例；Gaussian 稳定积分、
  非阿基米德二次型维数界等较长证明以源码中的关键步骤和类型连接抽查为主。
- 未独立检索论文所引全部外部参考文献，亦未另行证明与其他作者选定的抽象
  metaplectic 模型之间的同构。本项目使用实际 Schrödinger 交织群导出子群这一模型；
  所检查的满射、精确中心核、覆盖和规范算子证据符合本报告核查的原文接口。
- 没有另列未经证实的数学疑虑；上述限制不能解释为已发现数学错误。
