# Weil 指数恒等式续作独立审查

日期：2026-10-22。审查者为未参与实现、隔离上下文启动的独立 reviewer。未读取既有审查报告、对话历史或作者自评，未递归委派，未修改项目数学源码。任务文档中的范围与验证陈述作为待核对材料，未作为正确性的依据。

## 总体结论

**新增 4 个定义、22 个定理的有限交付范围通过本次实质审查；未发现这些新增声明的数学错误、假设偷换或证明漏洞。用户要求的总目标仍未完成，不能据此宣称“平方特征及导出核二阶约束已完成”。**

独立运行外部冻结 checker，契约、导入覆盖、构建、最终环境与公理审计全部通过。唯一的实质发现是下述 P1 完整性缺口；它不是对已交付恒等式正确性的否定。README、任务清单与 STATUS 对范围缺口作了明确披露，本次未发现虚报完成的文档表述。

## 文件、版本及范围

原始目录：`/private/tmp/char2theta-weil-square-20261022/original`。
候选目录：`/private/tmp/char2theta-weil-square-20261022/candidate`。
实际安装目录：`/Users/zheli/科研/AI4MATH/Char2Theta`。
安装复核日期：2026-10-22；本次补充复核未修改数学源码，未重复构建未改动源码。

以下六个文件逐项重算 SHA-256，与 `docs/tasks/weil-index-identities/REVIEW_TARGET.sha256.json` 完全一致。报告针对这些内容，而非仅针对时间戳或 Git HEAD。

| 文件 | 原始 SHA-256 | 审查版 SHA-256 |
| --- | --- | --- |
| `Char2Theta/Section1/DyadicWeil.lean` | `ae5bd240ec84f277832ddc6ded4bde03ae019e7833c1711ed0e87e4a8c388835` | `499ece5432d453da4040b3c38d3e32b93d991bb845cfc97816fc46dc0d22bb27` |
| `README.md` | `c0280a06197dc74e3a25a2bc72401651b29531f1c0e8ea8331f81eb5be9b1b68` | `4230cda5abd3499d86e0be857b692da4e648066ce8e1e78d88abbbe975fa1b47` |
| `harness/tasks.json` | `9fe0de2eb2332ef2fc9509861589323d126c99a8aba58440827e1dab16bc8f29` | `44d72eb55eac3bc7d8519c1664184980696c1f8df182d062feea93ffd565c194` |
| `harness/tasks/weil-index-identities.json` | `新增文件` | `b8a0a9aabdcfabe91d6f039e24b5cb64b4d74a5648866dd37d4af429bdc26a4c` |
| `docs/tasks/weil-index-identities/PLAN.md` | `新增文件` | `389e68efadccef22312dc9f58cc1c96b234efdcf2d101c738bc93f2af890fb83` |
| `docs/tasks/weil-index-identities/STATUS.md` | `新增文件` | `b68dd4139d3e1e0567970b8571312d8f76dc175369802aaab16d91c60f8d497e` |

对比确认数学源码只改动 `Char2Theta/Section1/DyadicWeil.lean`：新增一个 mathlib 导入、更新开头范围说明，并在原文件末尾追加定义和证明。原有数学声明、定义及证明保持不变。原六文件交付的其余改动限于表中所列任务文档、README 和任务索引；本次补充复核另纳入下文的 `VERIFICATION.json`。工具链、依赖锁、`Audit.lean`、checker 源码、原始 PDF 未变。

固定 Lean 为 4.32.0，mathlib 锁定为 `81a5d257c8e410db227a6665ed08f64fea08e997`。本次审查涵盖全部新增源码、全部上述文档差异，以及它们依赖的 Haar 模数、Fourier 换元、Gaussian 稳定积分、二次型极化和实际交织群的相关上下文；没有对未改动项目的全部既有数学证明重新逐行审稿。

## 确认的发现

### P1：用户要求的实际平方特征及导出核结论尚未交付

- **位置**：`Char2Theta/Section1/DyadicWeil.lean:3571` 的既有 `derivedIntertwinerKernel_scalar`、`:3580` 的既有中心性结论，以及新增部分 `:3592–4034`；`harness/tasks/weil-index-identities.json` 的全部 26 个 `targets`；`docs/tasks/weil-index-identities/STATUS.md:3–5,30–36`；`harness/tasks.json:68–89`。
- **证据**：新增目标均为 Weil 指数、Gaussian 积分或坐标乘积测度的定义与恒等式。没有构造定义域为原有 `LocalIntertwiner F n ψ hψ` 的乘法特征，没有证明该特征对 `localIntertwinerScalar c` 取值为 `c²`，也没有新增针对实际 `localIntertwinerDerived` 中核元素的 `c²=1` 定理。既有 `derivedIntertwinerKernel_scalar` 仍只给出标量的存在性。文档第 30–36 行也明确列出判别式平方公式、群乘法相容性／表示无关性和核平方结论为未完成事项。
- **影响**：当前结果不足以验收用户的总目标。平方类不变性和平方系数时指数为一，不蕴含秩一归一化指数平方的乘法性；对角乘法性与双曲平面公式也没有自行构造实际交织群上的群同态。即使完整 harness 返回 `VERIFIED`，它也只验证此处明确列出的前置任务。
- **建议**：继续证明适用于原有一般 dyadic 域的所需平方恒等式，并把实际交织算子的乘法关系和表示无关性连接到一个真正的群同态；证明其标量限制为平方映射，再利用交换子在交换群值特征下取值为一推出实际导出核标量的平方为一。将这些结论加入新的冻结任务目标，保留现有对象、假设和已通过的前置结果。若此次只交付前置结果，必须保留总目标未完成的状态，不能把该缺口标为修复。
- **分类与状态**：确认的完整性缺口，**未解决**。这是用户总目标与实际交付的差异，不是已新增定理中的反例，也不是未验证猜测。

除此之外，未发现需要修正的新增数学错误、错误引用、隐藏假设或有实质影响的记号／文风不一致；未为凑数添加可选风格问题。

## 实质审查依据

1. **二次型与换元定义。** `LocalQuadraticDatum.neg` 的极化映射为 `-B`，`congr e` 为 `eᵗ B e`，与原有配对 `2x·y` 和 `map_add` 契约一致。`congr_dualForm` 的逆转置方向正确。没有把一般二次型改成标量型来替代原有对象。
2. **共轭与 Haar 因子。** 负号公式使用两个稳定截断半径的共同上界和加法特征的单位模性质，未交换未经证明的非绝对收敛积分。`localGaussianIntegral_congr` 的因子为完整 `δ(e)`；`gaussianFunctional_linearChange` 的平方根来自已经归一化的线性拉回。`localWeilIndex_congr` 中 `δ(e)` 与 Gaussian 积分的逆模数相消，正因子及倒数方向一致。
3. **平方类恒等式。** `localWeilIndex_scalar_mul_sq` 使用可逆标量换元 `x ↦ bx`，其二次型系数变为 `ab²`，没有要求 `-1` 为平方。两条秩一归一化定理沿用 `γ(ax²)/γ(x²)` 的既有定义；分母非零来自既有单位模定理。这些结论的范围与文档相符。
4. **乘积测度与稳定积分。** `rankOnePiEquiv` 只是把每个坐标重写为 `Fin 1 → F`。`latticeFourierHaar_rankOnePi_map` 用 Haar 唯一性与 `2𝒪ⁿ` 上的精确质量识别乘积测度，没有暗换 Haar 归一化。Fubini 直接复用固定 mathlib 的 `MeasureTheory.integral_fintype_prod_eq_prod`；该定理在当前 Bochner 积分约定下不要求另外提供可积性假设。闭球指标函数按 Pi 范数分解，有限个秩一稳定阈值可取共同上界。空积与 `n=0` 未被额外非空假设排除。
5. **Weil 指数乘法性与双曲平面。** `localWeilIndex_eq_div_norm` 使用已证明的 Gaussian 模长公式，得到 `C(Q)/‖C(Q)‖`；再由乘积范数得到对角乘法性。`localWeilIndex_hyperbolic_diagonal` 精确证明 `a x₀²-a x₁²` 的指数为一。文档没有把这条模型公式冒称任意正交和的完整 API，也没有声称已完成任意非退化型的判别式平方公式。
6. **原文与 dyadic 修正。** 核对 `docs/Char2Theta.pdf` 第 3–4 页 §1.3 的有限 `F/ℚ₂`、导子理想条件和 Fourier 因子约定。核对 Chinello–Turchetti 的 Proposition 3.2、Theorem 4.5、§4.3 公式 (22)–(23) 及 §5 Lemmas 5.1–5.2／Theorem 5.3，并视觉检查相关页和 Addendum。Addendum 保留平方公式并修正 dyadic 未归一化 Weil 指数的一般单位根阶数；当前源码没有采用错误的普遍四次单位根断言。原文仅作为数学参考，未进入 Lean 公理集。
7. **文档连续性。** README 覆盖表、任务索引、PLAN 和 STATUS 区分了前置恒等式与实际群特征；阶段之间的新增内容和未完成事项可追踪。新增注释沿用已有对象与术语，没有影响正确性的重复或表达缺失。

## 独立机械验证

审查者直接调用 `/private/tmp/char2theta-weil-square-20261022/trusted-v3/checker.py`，指定候选根目录及外部状态目录，未依赖候选 `scripts/check.sh` 自报成功。三个外部版本的 `checker.py` 均与原始项目 `scripts/harness.py` 字节相同，冻结的 `Audit.lean` 亦与原始文件相同。

本次独立运行记录：
`/private/tmp/char2theta-weil-square-20261022/trusted-v3/runs/20261022-170519-71f013df/result.json`。

| 检查 | 本次结果 |
| --- | --- |
| 冻结陈述、定义、上下文及受保护文件契约 | 通过 |
| 静态源码／导入覆盖 | 通过，8 个模块 |
| `lake build` | 退出码 0 |
| 最终环境目标、所属模块和类型 | 通过，26 个目标 |
| 原有完整公理审计 | 通过，1618 个声明，仅 `propext`、`Classical.choice`、`Quot.sound` |
| 项目源码中的 `sorry`、`admit`、`axiom`、`native_decide` 搜索 | 无命中 |
| 额外独立导入与关键声明完整类型／公理打印 | 退出码 0 |

额外类型／公理检查见 `/private/tmp/char2theta-weil-square-20261022/reviewer-checks.lean` 和同名 `.log`。检查了新构造的隐式实例、换元公式、秩一平方公式、乘积测度与对角／双曲公式，没有发现额外数学假设。此次没有可直接调用的 Lean LSP 工具，使用项目根目录下的 `lake env lean` 降级验证。安装补充复核阅读了保存的 LSP 原始记录；其支持的精确范围见下文。

## 安装版本与验收记录补充复核

实际安装目录的六个清单文件已逐项重算哈希，与上表及最终候选版本完全一致，因此原有实质数学审查适用于实际安装版本。新增 `docs/tasks/weil-index-identities/VERIFICATION.json` 在候选目录和实际安装目录中也逐字节一致，SHA-256 为：
`79e16e79fe5c4068763a7fa118131063a5acfbd37082c89e04a3c6dc6647ba7c`。

补充证据根目录：`/Users/zheli/科研/AI4MATH/review/char2theta_weil_index_20261022`。
实际完整验收记录：`trusted-final/runs/20261022-170842-0319e194/result.json`。
该记录 SHA-256：`b39363056b0da460e8026061e5cf74876fe5b8d9db18c02d474ca937990ebf94`。

独立读取其原始日志确认：导入检查覆盖原有 8 个模块；`01-build.log` 记录成功完成 3717 个构建任务；`02-inspect-environment.log` 包含 4 个定义、22 个定理，所有声明记录与审查者先前独立运行的对应环境结果完全相同；`03-audit.log` 记录 1618 个项目声明仅依赖允许的三个公理。全部运行阶段退出码为 0，无超时，结果为 `VERIFIED`。这是对保存的实际安装验收证据的独立复核，不是本次重新发起的第二次构建。

直接比较归档 `candidate-trusted-v3/baseline.json` 与 `trusted-final/baseline.json`，未依赖单独给出的比较摘要：

| 基线／安装项目 | 复核结果 |
| --- | --- |
| 归档 candidate v3 与最初审查用临时 v3 基线 | 完全一致 |
| `schema`、任务对象、源码清单、目标类型、可信程序哈希 | 完全一致 |
| 216 个契约文件清单、可编辑证明名单、声明／定义骨架哈希 | 完全一致 |
| 两个基线的差异 | 项目根路径；`DyadicWeil.lean` 的整文件哈希由冻结时版本改为完成证明后的 `499ece…bb27` |
| 实际目录与 final 基线的 216 个契约文件哈希 | 全部一致 |
| `checker.py`、`Inspect.lean`、`Audit.lean` | 两个归档状态与最初审查状态均逐字节一致 |
| 持久 original 归档与最初 original 快照 | 全部 349 个文件哈希一致 |
| 实际目录相对 original 的既有文件 | 只变化 README、任务索引、DyadicWeil；无缺失原文件 |
| 实际 Git HEAD、mathlib HEAD、活动状态指针 | 与 `VERIFICATION.json` 的记录一致 |

上述基线差异没有放宽可编辑范围，也没有修改陈述或定义契约。实际运行没有额外的 `inspect-commands` 子进程是因为当前文件哈希直接匹配 final 基线；核对 checker 的 `contract_check` 实现后确认该快速路径符合设计。候选版本此前相对原 v3 基线的证明体契约检查已经由审查者独立完整运行通过。

另对 `lsp-session.jsonl` 做了限定复核：最终 `lean_diagnostic_messages` 请求指定 `start_line=3970`，返回 `success=true`、`partial=false`、空 `items`；不能将这一条结果单独用作整文件无警告的证据。日志中两次后期 `lean_run_code` 返回过期导入消息，且均未成功；另有一次较早搜索因未知标识符失败。这些探索调用不承担交付证明验证，完整构建与公理审计另有通过记录。记录所称客户端退出码与传输关闭警告未在此 JSONL 中体现，本次不独立认证该进程生命周期描述。`commit_created=false`、`pushed=false` 不属于数学验收日志可完整证明的历史行为；本次仅核实 Git HEAD 保持记录值，reviewer 未执行提交或推送。

`VERIFICATION.json` 明确将用户总目标记为 incomplete，与 P1 及实际源码一致。本次安装复核没有新增数学或契约错误发现，也没有消除 P1。此处提出的 LSP 范围澄清已在最终 STATUS 与 VERIFICATION 中完成，详见以下最终复核。

## 最终文档澄清复核

在安装复核后，主 agent 对 `STATUS.md:65–66` 和 `VERIFICATION.json` 的 `lsp_final_diagnostics` 作了同一项澄清：末次 LSP 诊断只覆盖第 3970 行起的请求范围；整文件有效性另据完整构建与审计。审查者将这两处文字还原后重算哈希，均恰好等于上一审查版，确认除此之外没有内容变化。该澄清与原始 LSP 请求和返回一致，已解决此前可选的证据范围说明问题。

已再次校验最终候选与实际安装版本全部六个清单文件及新增记录。当前 `STATUS.md` 和 `VERIFICATION.json` 哈希已更新在上文；清单 `REVIEW_TARGET.sha256.json` 的最终 SHA-256 为 `bcf7e9e144a5b7ad06ef4492ab86707d8b2b7ce5c7dcb0de7c7b2283b29992ab`，其中各项与文件实际哈希一致。数学源码、README、任务清单和 PLAN 的哈希均未变化，因此无需重复构建，既有数学审查及机械验收结论继续适用。唯一未解决的实质发现仍为 P1 的用户总目标完整性缺口。

## 未验证事项与交付限制

- P1 所列实际特征、其标量限制及导出核 `c²=1` 缺失；相应的后续二重覆盖与完整 Weil 表示也不在本次通过范围。
- 未对固定 mathlib 中“所有可能完成该任务的路线”作穷尽搜索；不能从未找到现成引理推断无法继续证明。
- 本次使用现有固定依赖和构建缓存执行完整项目验收，没有清空全部依赖后重建工具链／mathlib。既有项目声明的公理依赖全量检查通过，但未逐行重新证明所有历史结果。
- 文献与项目归一化的一致性做了数学与源码核对，未另建 Lean 定理来同构文献作者的整套对象。文献自身未形式化的局部算术结果不能据此视为已在项目中证明。
- 实际安装六文件和新增 `VERIFICATION.json` 已按上述哈希纳入复核；报告最终复制／打包后应保持这些内容及本报告不变。本报告不认证之后发生的未复核修改。
- 本报告未将尚未解决的完整性缺口标为通过。后续若修改数学源码、目标陈述或关键范围文档，需按新哈希复核受影响部分。
