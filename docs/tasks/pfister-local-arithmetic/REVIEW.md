# Pfister 局部算术准备：独立审查报告

审查日期：2026-10-27。审查者未参与起草，采用隔离上下文，未读取主对话、作者过程日志或其他审查报告，也未继续委派。候选文件未被审查者修改。

## 版本与范围

原始快照：`/private/tmp/char2theta-pfister-20261027/original`。候选快照：`/private/tmp/char2theta-pfister-20261027/candidate`。本报告以文件 SHA-256 标识版本，不以 Git 提交代替未提交文件的身份。

| 文件 | 候选 SHA-256 |
| --- | --- |
| `Char2Theta/Section1/DyadicWeil.lean` | `b745368fd45405199c718134764857236bf558fff173b26432ea15b9610872df` |
| `README.md` | `a7bf49a7a649b2dec2303b69217a3c46f59901c373bec90ef83090248e4a88fa` |
| `harness/tasks/pfister-local-arithmetic.json` | `0d16b6d0664604fe5f433e785fafc08433873f86a97ab3a45a568f9b15c3c32f` |
| `docs/tasks/pfister-local-arithmetic/PLAN.md` | `82de80bc0910066975f878832b3d3a6e5d03a43cb5e22c90ba5b84b296181f5b` |
| `docs/tasks/pfister-local-arithmetic/STATUS.md` | `a0b4fa9b619764159e8fc7448c27e7e0c15d1172e6f79f96f382745265cbf809` |

原始 `DyadicWeil.lean` 的 SHA-256 为 `b814e66a37b60355cb16af6583a3410ffb82441d64545d6eac21ae2472f9ff79`。外部 `trusted-v1/baseline.json` 的 SHA-256 为 `baf3481bfc45c252f66739531ac233181925d54db8f2eab82377f4ffaff72cf0`。

对比覆盖上述五个变更文件；实质证明审查覆盖新增第 4261–4377 行及其所用有限 dyadic 域实例、二次型定义、既有 Weil 指数归一化、负型与换元公式、秩一归一化和 Pfister 等价归约。另核对项目 PDF 第 3–4 页的域、导子与 Fourier 约定，以及锁定 mathlib 源码。工具链为 Lean 4.32.0；mathlib 实际 HEAD 与锁文件一致，为 `81a5d257c8e410db227a6665ed08f64fea08e997`，其工作目录未报告修改。

本次采用项目 `char2theta-proof` 的只读审查流程。未发现可用的 Lean LSP 工具，故用 `lake env lean` 编译独立检查文件；未运行证明修改、提交或推送操作。

## 总体结论

**三个新增辅助引理通过本次实质审查与独立 Lean 检查，未发现其数学错误、隐藏额外前提、异常公理依赖或极化约定错误。原始要求的任意系数 Pfister 平方公式及 `h` 的乘法性仍未完成，不能判为原始任务验收通过。**

README、PLAN 和 STATUS 如实区分了辅助成果与原始目标；未发现把归约或各向异性分支冒充一般结论的表述。下列 P1 是目标完整性阻塞，不是已经证明的三个引理存在逻辑错误。

## 按严重性列出的发现

### P1｜确认未完成：两个原始验收目标仍不在交付证明中

- **位置：**`harness/tasks/pfister-local-arithmetic.json:9–22`；`Char2Theta/Section1/DyadicWeil.lean:4239–4254, 4261–4377`；`docs/tasks/pfister-local-arithmetic/STATUS.md:3–6, 31–35`。
- **证据：**冻结目标只有 `exists_small_quadratic_root`、`anisotropic_polar_norm_sq_le`、`anisotropic_norm_add_le_max`。候选源码对比没有新增以 `localWeilIndex … ![1,-a,-b,a*b] ^ 2 = 1` 为无条件结论的定理，也没有新增 `rankOneWeilSquare … (a*b) = rankOneWeilSquare … a * rankOneWeilSquare … b` 的一般定理。独立打印的既有 `rankOneWeilSquare_mul_iff_pfister_sq` 类型仍为这两者之间的 `↔`，自身不提供任一方向的事实。
- **影响：**即使当前冻结辅助任务的 checker 全部通过，仍不能满足对任意 `a,b : Fˣ` 的原始验收目标；局部算术估计尚未接入所需的 Pfister 论证。
- **建议：**继续证明足以覆盖全部 `a,b` 的局部算术结论及其与现有二次型的联系，再用既有指数不变性和等价归约完成两个终点定理。若采用四元数路线，需完成范数表示 `-1`、对应可逆线性换元及各向同性/各向异性情形的覆盖，不能将各向异性加入最终目标的前提。应为这两个终点声明另建完整任务快照并执行验收；在此之前保留当前“未完成”的状态。
- **状态：**未解决。现有文档已经准确披露，单纯修改文档不能消除数学缺口。

未发现其他需要修正的确认问题。未提出仅凭风格偏好、假想风险或强行一般化的改动要求。

## 数学、假设与约定核查

1. **小根定理（4270–4301 行）。**在半径 `‖c‖` 的闭球上，`f(t)=t²+c` 映入自身；`f(t)-f(u)=(t-u)(t+u)` 和超度量不等式给出 Lipschitz 常数 `‖c‖<1`。闭球完备性来自既有有限扩张完备实例。起点 `0` 与有限距离条件均已提供；`c=0` 时半径及收缩常数可为零，无遗漏的非零假设。固定点等式准确等价于 `t²-t+c=0`。

2. **极化估计（4307–4357 行）。**这里 `B=Q(x+y)-Q(x)-Q(y)`，确实是 mathlib 的 `QuadraticMap.polar`，未除以二。否定不等式后，证明先得到 `B≠0`、`y≠0` 及 `Q(y)≠0`，因此后续消去分母合法。取 `c=Q(x)Q(y)/B²` 和 `r=-(B/Q(y))t` 后，展开得到 `Q(x+r•y)=(B²/Q(y))(t²-t+c)=0`。各向异性只用于推出 `x=-r•y`；再由 `polar Q y y=2Q(y)` 得到 `1=2t`，与 `‖2‖≤1`、`‖t‖≤‖c‖<1` 矛盾。论证不需要 `M` 有拓扑或有限维结构，实际类型也没有这些额外条件。

3. **非阿基米德不等式（4361–4374 行）。**由非负实数的平方估计得到 `‖polar Q x y‖≤max(‖Q x‖,‖Q y‖)`，再对 `Q(x)+Q(y)+polar Q x y` 两次使用域的超度量不等式。两个大小分支覆盖了相等与为零的边界情形。

4. **实际假设。**独立打印的三个声明都只要求既有 `NormedField F`、`NormedAlgebra ℚ_[2] F`、`FiniteDimensional ℚ_[2] F`。后两个另显式要求 `AddCommGroup M`、`Module F M` 和 `Q.Anisotropic`。未出现 Hensel 性、局部互反律、剩余域性质、范数满射性等未证明的新参数。辅助引理中的各向异性条件清楚可见，未改动已有最终目标类型。

5. **既有归一化保持。**源码对比没有改变 `LocalQuadraticDatum`、`localWeilIndex`、`normalizedRankOneWeilIndex`、`rankOneWeilSquare` 或测度定义。尤其 `LocalQuadraticDatum.polarEquiv` 依照 `Q(x+y)-Q(x)-Q(y)=2∑xᵢ(B y)ᵢ` 定义，与本次未除以二的 `QuadraticMap.polar` 是不同层次的对象；新增代码没有混用二者。PDF 的正 Fourier 核 `ψ(2x·y)` 与既有实现一致。

6. **mathlib 复用与文档。**收缩步骤直接复用 `ContractingWith.exists_fixedPoint'`，二次型步骤复用 `QuadraticMap` 的极化、齐次性与各向异性 API。没有重建固定点理论或新建数学定义/Lean 模块。局部搜索未发现应直接替代这三个证明的同型二次型范数定理；不把这一有限搜索当作对 mathlib 的穷尽性结论。新增末节的层次、docstring 和证明密度与上下文相容；文档中的三段证明说明各有内容，没有需要删减的明显重复。

## 独立机械核验

独立检查文件为 `/private/tmp/char2theta-pfister-20261027/reviewer/Review.lean`，输出保存在同目录 `lean-check.log`。该文件导入候选模块，将全部新增证明正文放入独立命名空间重新编译，并对候选的三个实际声明执行 `#check @…` 与 `#print axioms …`，另打印既有 Pfister 等价归约类型。命令退出码为 0。

三个实际声明的传递公理依赖均精确为：

```text
propext, Classical.choice, Quot.sound
```

没有 `sorryAx` 或自定义公理。新增证明没有改变已有声明的证明体。

另读取外部冻结程序及其完整记录：`trusted-v1/runs/20261027-160939-9f898771/result.json` 为 `VERIFIED`，其中陈述/源码契约、导入覆盖、`lake build`、最终环境目标类型检查、原有 `Audit.lean` 均已通过。审计覆盖 1654 个项目声明（含私有及生成声明），仅允许上述三项标准公理。该完整记录来自外部冻结 checker，本审查没有以候选内自行声明的通过状态替代它，也没有重新执行整项目构建。

## 参考核查与验证边界

- 项目 `docs/Char2Theta.pdf` 第 3–4 页支持当前有限 dyadic 扩张、导子理想和 Fourier 核约定；本次没有重新审查整篇论文或此前全部解析形式化。
- 已查阅 Voight 的[第 13 章](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_13)，尤其 Lemma 13.4.9：非阿基米德局部域上四元数约化范数的像是整个乘法群。因此 STATUS 的范数表示 `-1` 路线在通常数学意义下有依据；本次交付尚未把该结果形式化，文献不能替代 Lean 证明。
- 对 STATUS 的外部库说明，已在指定提交读取 [Axioms.lean](https://github.com/roed-math/gq2-lean/blob/3c7b1abaf04ec8424decc2b1eb1b91bfe0ce5a33/GQ2/Foundations/Axioms.lean) 和 [LiteratureInputs.lean](https://github.com/roed-math/gq2-lean/blob/3c7b1abaf04ec8424decc2b1eb1b91bfe0ce5a33/GQ2/Foundations/LiteratureInputs.lean)，确认所述 Hilbert 范数准则分别是公理及输入字段；也核对了 [UnitNormIndex.lean](https://github.com/roed-math/gq2-lean/blob/3c7b1abaf04ec8424decc2b1eb1b91bfe0ce5a33/GQ2/UnitNormIndex.lean) 的参数及 [UnramifiedQuadraticNorms.lean](https://github.com/roed-math/gq2-lean/blob/3c7b1abaf04ec8424decc2b1eb1b91bfe0ce5a33/GQ2/UnramifiedQuadraticNorms.lean) 中的非分歧条件。没有审计或构建整个外部项目，也不据此断言其中全部结果都不可复用。
- 快照与编译记录不能证明作者在快照外的所有历史操作；本次审查自身未提交、未推送。报告只认可列明哈希的候选版本。后续修改证明、陈述、依赖或相关文档，应复核受影响部分并更新本报告。

目前没有额外未验证的具体数学疑虑；未完成事项是上列已确认的原始目标缺口，验证范围限制如上。

## 最终安装版复核（2026-10-27）

最终安装项目为 `/Users/zheli/科研/AI4MATH/Char2Theta`，持久证据目录为 `/Users/zheli/科研/AI4MATH/review/char2theta_pfister_local_arithmetic_20261027`。本节将前述版本结论扩展到下面核实的安装版，而不是仅适用于临时候选目录。

### 文件身份与声明

独立逐字比较确认：最终安装版的八个 Lean 源文件均与已审且已验收的候选一致；本报告版本表中的五个文件哈希全部不变。`REVIEW_TARGET.sha256.json` 列出的源码、文档、任务清单、工具链、依赖锁和 Audit 共九项哈希全部符合实际文件。原始快照包含 363 个文件，其中只有 `README.md` 与 `Char2Theta/Section1/DyadicWeil.lean` 的既有内容发生改变，符合 `VERIFICATION.json` 的对应声明。新任务文档属于新增文件，不计作被改写的原始文件。

在最终项目根目录重新运行同一独立检查文件，退出码为 0，输出保存于 `/private/tmp/char2theta-pfister-20261027/reviewer/installed-lean-check.log`。三个新增声明类型、三个标准公理依赖及既有 Pfister `↔` 的类型与首次审查相同。**原始两个目标仍未完成，P1 继续保持未解决；没有因安装或重新验收而产生新的数学结论。**

### 实际目录验收与两份基线

实际目录的完整记录为 `trusted-final/runs/20261027-162130-92cba52a/result.json`，状态为 `VERIFIED`，项目根目录与安装目录一致，所有记录阶段退出码为 0、无超时、无错误。Audit 仍覆盖 1654 个项目声明，并仅允许 `propext`、`Classical.choice`、`Quot.sound`。安装版 `.harness/active.json` 指向此 `trusted-final`。

独立重新计算两份基线的字段比较，确认 `baseline-comparison.json` 所列比较结果准确：`task`、`source_files`、精确编码的 `targets` 类型、`trusted_files` 和所有非证明契约相同；证明允许列表与 `skeleton_sha256` 也相同。只有 `DyadicWeil.lean` 的完整源文件哈希从原冻结证明骨架变为完成的证明体哈希。最终基线保护的文件内容均与安装文件匹配。持久目录中的 `candidate-trusted-v1/baseline.json` 与最初临时目录中的原基线逐字相同，没有通过改写旧基线消除路径约束。

`cross-root-contract-attempt.json` 记录的是用绑定临时候选路径的旧基线去检查实际安装路径，程序以 `Unsupported baseline or different project path` 拒绝。检查器代码先判断根路径，后执行源码契约；本审查另独立重现了退出码 1 和同样信息，结果存于 `reviewer/cross-root-recheck.json`（临时审查目录）。因此，这次拒绝既不是源码契约检查通过，也不是发现源码内容违反契约；它没有验收实际项目。实际目录由另建且完整通过的 `trusted-final` 验收，两次运行的适用范围在最终 `VERIFICATION.json` 中已正确区分。

### 最终验收文档的核查与限制

已核实 `VERIFICATION.json` 的项目路径、当前 HEAD `ce6f2d755f7cf215d2549eae88d4fa5e5203cd9c`、源码哈希、三个辅助目标、八个模块、1654 项声明审计、原始目标未完成状态、证据路径、基线比较和跨目录拒绝说明。其 LSP 记录中最后一次从第 4260 行起的诊断确为 `success=true`、`partial=false`、空诊断列表；早先试验中的错误和警告不属于最后的诊断结果。本审查自身仍使用独立命令行编译，未另建 LSP 会话。

`lsp-session.jsonl` 是调用/结果记录，不包含宿主进程退出元数据，因此 `lsp_transport` 中“Exit 0、无清理警告”的进程级表述未获本审查独立确认；这不影响已核实的最终诊断、独立编译和完整 checker 结果。`commit_created=false`、`pushed=false` 仍属于执行者的操作声明，不能仅由交付快照证明全部历史行为。除此之外，未发现最终安装版或验收文档中的新确认错误。

本次复核对象的补充 SHA-256 为：

| 文件 | SHA-256 |
| --- | --- |
| 安装版 `docs/tasks/pfister-local-arithmetic/VERIFICATION.json` | `e0920357ddaaf02c0ed968739833c7731733d0b8772957bd504b7e2ca79eec34` |
| 安装版 `docs/tasks/pfister-local-arithmetic/REVIEW_TARGET.sha256.json` | `582508aa1cdd42895b1b0ad109e1b81d62fbc543ecf5819c75a00454ec29e2b0` |
| `trusted-final/baseline.json` | `969befce3a4e62270abfb48b485ff1efc664fec39d997c36896142393336dbfe` |
| `trusted-final/runs/20261027-162130-92cba52a/result.json` | `706e75551b90b9edb5669843e91b64c728fa80160dbcc8b42b8225ffdbac3279` |
| `baseline-comparison.json` | `415c018464fbaa7f7e027ce1dac032e46d33b03d372679a9de917e7a434d0e70` |
| `cross-root-contract-attempt.json` | `5bdd245e625f743c423e3814a6ea95c2dead9566d31c1a39ea54f3a47a800007` |

复核未修改项目源码或项目文档；仅更新本独立报告和临时审查证据。辅助成果通过与原始任务未完成的两项结论保持不变。
