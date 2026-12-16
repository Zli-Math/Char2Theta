# 独立审查：积分规范根生成性与原格表示不可约性

日期：2026-11-05。审查角色：未参与编写的独立 reviewer，使用隔离上下文；未读取主 agent 对话或其摘要，未递归委派，未修改项目源码。

## 受审版本与范围

- 原始项目持久副本：`/Users/zheli/科研/AI4MATH/review/char2theta_lattice_generation_20261105/original`（初次读取的是同一原始项目的临时工作副本）。
- 候选项目：`/private/tmp/char2theta-lattice-irred-20261105/candidate`，仅为受审工作副本，非最终交付位置。
- 最终交付根：`/Users/zheli/科研/AI4MATH/Char2Theta`。已独立逐字节比较下列八个受审文件，均与候选一致。
- 新文件 `Char2Theta/Section2/LatticeRepresentation.lean`，1107 行，SHA-256：`e6f7cfa71579ebe5fef9f2e3c11611fbb085abc7ff986d106f3e493b6e65067f`。
- 其他受审文件：`Char2Theta.lean`、`README.md`、`harness/tasks.json`、`harness/tasks/lattice-irreducibility.json`，以及 `docs/tasks/lattice-irreducibility/{PLAN,STATUS,FORMALIZATION}.md`。最终复核另包括 `VERIFICATION.json`，修正后的 SHA-256 为 `856d348e4a9180ccb879331fa052af29f221133026fc0825cac039c6d67ef7e8`。
- 数学参考：实际渲染阅读 `docs/Char2Theta.pdf` 第 3–4 页的 §1.3、§2.1 和命题 2.1；核对原项目实际交织群、导出群、整数原像、规范根、Weil 指数、有限格模型及 `tauL` 的相关定义和定理。固定 mathlib 源码用于检查 `Subgroup.closure`、`Representation.IsIrreducible`、矩阵 transvection 等接口。

以下源码行号均对应上述 SHA 的新文件，或明确标出的既有文件。

## 总体结论

**实质审查通过：未发现需修正的数学错误、目标替换、额外数学假设、证明缺口或新增公理。** 交付内容证明了正秩时积分规范根提升代数生成原 `metaplecticK`，并证明原 `tauL` 的 mathlib 不可约性。既有格稳定性和维数定理补齐命题 2.1 的其他部分。不可约性定理确实允许零秩；生成性保留原文的正秩条件。

候选文件已由 reviewer 独立直接运行 Lean 检查通过；关键定理完整类型及公理依赖也已独立检查。此前 v6 外部完整验收以及最终交付根完整验收的原始记录均已核查通过；20 项目标的名称、种类、所属模块和精化类型保持一致。发现的一项低严重性文档路径错误已修正并由 reviewer 复核关闭。**最终版本无未解决的确认问题。**

## 按严重性列出的发现

### 确认错误

未发现数学源码中的确认错误。发现以下一项低严重性验证文档错误，已修正并复核：

- **[低，已修复] 审计证据路径编号错误**。位置：`docs/tasks/lattice-irreducibility/VERIFICATION.json:105`，JSON 字段 `/audit/log`。初审版本 SHA `5896f928e223ef5bb4e743af5e9f9abb286382788b6942e8e37805f8d2218562` 指向最终运行目录下不存在的 `04-audit.log`；实际文件为 `03-audit.log`。影响：读者按验证文档无法直接打开原始公理审计证据，不影响证明或实际审计结果。建议和已实施修正：改为真实的 `03-audit.log`。reviewer 已核验修正后的 SHA、路径存在性和原始日志内容，确认审计 2180 个项目声明且只允许标准三公理。本项关闭，无待修正项。

### 未验证事项

没有悬而未决的具体数学疑虑或交付验证问题。审查边界如下：本审查核对了新增证明使用的既有接口与相关证明上下文，并核验传递公理依赖；没有重新逐行审查此前全部数学模块、整个 mathlib 或 Lean 内核。没有把作者的 STATUS/FORMALIZATION 说明用作数学证明证据。

### 可选改善

未发现需要专门提出的可选修改。新增文件规模主要来自本任务实质需要的局部整环消元、单位 Weil 缺陷和精确群算子连接；未发现删除后仍能同样清楚保留依赖和条件的显著重复段落。无需为了个人风格重写既有内容。

## 实质核验依据

### 1. 原对象、假设与代数生成目标

原 `DyadicTopology.lean:868` 的 `Mp` 直接缩写实际 `localIntertwinerDerived`，`:883` 的 `metaplecticK` 沿用 `integralDerivedIntertwinerGroup`；原 `DyadicWeil.lean:4735` 附近将后者定义为实际投影下整个整数辛群像的原像。原 `DyadicTopology.lean:973` 的 `tauL` 直接沿用原 Schwartz–Bruhat 作用的格限制，未在新增文件中重新定义这些对象。

新增 `integralCanonicalRootSet`（733–741）包含长根、和根、差根及负长根、负和根；差根允许所有不同的有序指标，因此包括两种符号。`integralCanonicalRootGroup`（744–745）采用 mathlib `Subgroup.closure`，即所有包含生成集的子群之交，不是拓扑闭包。最终定理（1055–1104）的结论是该子群等于原 `metaplecticK` 的顶子群，不是投影像、稠密性或某个替代群。

独立读取最终环境类型确认：假设为既有有限维二进局部域、既有导子条件及 Borel 可测空间实例；生成性仅另带 `0 < n`，符合原文第 3 页 `n ≥ 1`。无非分歧假设，也没有把生成性、不可约性、单位缺陷或 Gaussian 关系当作假设。可测空间条件是既有实现接口，标准 Borel 实例可提供，并非新的算术限制。

### 2. 积分辛群投影的满射性

局部对称主元（57–74）先在剩余域取得对称矩阵，再逐项提升；任意选取的截面仍保持矩阵对称性，主元行列式由剩余非零提升为单位。

单位列与积分消元（77–242）保证消元所用倒数来自环内单位。分式域仅用于复用 mathlib 的 `Matrix.Pivot` 恒等式，最终通过单射回到原局部整环；未错误地把域上生成性直接当作整环上的生成性。递归中同时处理零维和最后坐标主元不是单位的情形。

对称上下剪切生成性（247–360）通过可逆对称矩阵根词、transvection 和对角消元，再用 Schur 分解覆盖一般辛矩阵。对称根分解（364–383）将非对角项正确配成两项，转为二次型时得到短根的系数 `2`（752–814）。投影满射（817–847）明确量化整个 `K (Integers F) n`。下剪切处使用负二次型，匹配已有正下块约定，符号未被略去。

### 3. 精确 Gaussian 标量与中心 −1

单位对角根词（865–954）保留 `localWeilScalar D / localWeilScalar standard`。证明从原 Bruhat 关系导出带 `c³d` 的根词，再利用真实 Fourier 算子的四次恒等式得到 `c⁴` 属于根生成子群，消去多余因子。没有假设纯 Fourier 元素本身属于所需根生成子群，也没有将 Weil 标量擅自设为一。

单位负 Weil 缺陷（579–706）使用已有二元型 Weil 指数的 `1` 与 `−1` 值。令原单位为 `a = 1 − 4c`，选 `2 = πt`，构造 `a + π` 和 `a(1 − 2tc)`；证明两者都为整数环单位，再通过两次二元 Gaussian 关系和平方不变性把负缺陷搬到这两个单位。所有除法均有单位或 Weil 指数非零证据。这里没有用含均匀化元的非单位参数冒充积分对角参数。

中心符号证明（957–1019）在某一实际坐标使用上述单位缺陷，以正秩选出该坐标，并比较精确对角根词的乘积；所得元素明确是 `localIntertwinerScalar … (-1)`。最后（1022–1052）把辅助四类二次根词映到原规范根子群，负根用参数取负精确匹配。生成结论随后结合既有实际导出核的 `1`/`−1` 分类、真实嵌入的单射性和积分投影满射完成。中心部分与投影部分均有证明，未遗漏覆盖群的第二个核元。

### 4. 原格表示的不可约性

平方同余引理（389–429）在一般分歧情形同样成立：由 `x² − y² = 4w`，`z=(x−y)/2` 满足整系数首一多项式 `z² + yz − w=0`，整数环整闭性给出 `z∈𝒪`；逆向直接展开。未误用剩余域 Frobenius 单射来处理可能含幂零元的 `𝒪/2𝒪`。

相位分离（434–463）使用真正的导子条件“对所有整数参数均平凡”等价于属于 `4𝒪`，不是错误的单点核等式。有限次乘子线性组合（22–54、466–497）在任意不变子空间内逐一消去其他坐标，再除以非零坐标，得到 delta 基向量。

实际 Weyl 系数非零（502–519）使用原 `tauL_integralCanonicalWeyl`：完整保留单位模长的 Weil 指数、正 Fourier 归一化因子，以及非零特征值乘积。最终不可约性证明（522–568）从任一非零不变子空间抽出一个 delta，施加同一实际 Weyl 元素后全部坐标非零，再抽出全部 delta 并使用既有有限基展开。证明同时展示表示空间非零，满足 mathlib `Representation.IsIrreducible = IsSimpleOrder (Subrepresentation ρ)` 的非平凡性要求。

零秩下标签集为单点，分离条件没有不同标签需要处理，delta 非零和 Fourier 非零论证仍适用。原 `tauL_finrank`（`DyadicTopology.lean:1021`）给出 `q^(en)`，稳定性已由原实际群表示构造提供。故新增结论与既有结果合起来确实覆盖命题 2.1。

### 5. 文档、范围和 Mathlib 复用

总入口仅将第二章依赖链终点改为新文件。与原始项目逐字节比较，所有既有数学模块未改；工具链、依赖锁、原 `Audit.lean`、检查脚本、检查器及源 PDF 均未改。新文件保持现有命名、原群和算子记号、中文模块导读和英文声明注释惯例。

新增证明实质复用了 mathlib 的剩余域、单位/行列式、分式域单射、transvection、矩阵重排与块分解、整闭性、有限和、子模及不可约性接口；没有另造这些基础理论。未进行全库穷尽搜索，因此不声称每个局部辅助引理都是绝对最短实现。

README、任务清单和交付说明一致区分已证的积分根生成性/命题 2.1 与尚未完成的深同余子群整体分裂、式 (2.6)、命题 2.3；没有将第二章整体宣告完成。没有发现修改旧记号或无关文档内容的情况。

## 机械验证与证据

1. reviewer 独立运行 `lake env lean Char2Theta/Section2/LatticeRepresentation.lean`，退出码 0，输出日志为空。持久证据：`/Users/zheli/科研/AI4MATH/review/char2theta_lattice_generation_20261105/reviewer-file-check.log`。
2. reviewer 独立临时文件 `ReviewerChecks.lean` 导入总入口，打印生成性、不可约性和单位负缺陷三个定理的完整类型及公理；命令退出码 0。三者均只依赖 `propext`、`Classical.choice`、`Quot.sound`。持久证据：`/Users/zheli/科研/AI4MATH/review/char2theta_lattice_generation_20261105/ReviewerChecks.lean` 和同目录 `reviewer-checks.log`。这三份独立检查文件与 reviewer 生成的临时原件逐字节一致。
3. 新文件静态检查未发现 `sorry`、自定义 `axiom`、`unsafe`、`native_decide`、`run_tac` 或 `implemented_by`。已直接阅读原公理审计程序，其遍历全部项目模块的声明，包括私有和生成声明的传递依赖。
4. 已核查 v6 原始 `result.json` 和构建/公理日志：五项执行阶段均退出 0，未超时；完整构建成功，审计 2180 个项目声明，仅允许三种标准公理。持久路径：`/Users/zheli/科研/AI4MATH/review/char2theta_lattice_generation_20261105/baseline-v6/runs/20261105-044546-418cdd2c/`。独立比较其源码副本 `verified-v6.lean` 与受审文件，唯一差异是模块导读注释。既有模块的 linter 警告不属于新增错误；新增文件的独立直接检查没有警告。
5. 最终交付根完整验收原始结果：`/Users/zheli/科研/AI4MATH/review/char2theta_lattice_generation_20261105/trusted-delivery/runs/20261105-045246-4f082d27/result.json`，SHA-256 `aac1bb5cf60b63ebffe15abbafdbebc71ad94bea01f6790088153d130befb9e9`。结果为 `VERIFIED`；四项实际执行事件 `inspect-imports`、`build`、`inspect-environment`、`audit` 全部退出 0、未超时。构建完成 3734 jobs；导入覆盖 13 个项目模块；`03-audit.log` 审计 2180 个项目声明。没有把源契约的哈希检查额外虚报为执行事件。
6. reviewer 直接比较持久目录下 `baseline-v6/baseline.json` 与 `trusted-delivery/baseline.json`：20 项目标记录的名称、种类、模块和精化类型完全一致。最终原始 `02-inspect-environment.log` 中的 20 项记录按声明名对应后也完全一致（列表顺序不同不影响结论）。三个可信程序的哈希相同，且已逐字节核对交付 `checker.py`、`Inspect.lean`、`Audit.lean` 与原始项目对应文件相同。
7. 已重新计算八个交付文件的 SHA，与 `VERIFICATION.json` 全部相符；重新计算最终 `result.json` 的 SHA 并逐项比较记录的阶段事件，也全部相符。Lean 固定为 `leanprover/lean4:v4.32.0`，mathlib 锁定 `81a5d257c8e410db227a6665ed08f64fea08e997`，与实际文件一致。当前 Git HEAD 与记录相符。LSP 原始记录末两次诊断为完整、成功、未超时、无诊断项；LSP 不替代本次独立直接 Lean 检查。旧 v1–v6 目录均存在；本次没有追溯重新执行全部历史尝试。
8. 修正验证文档后未修改数学源码；因此复核仅针对受影响的验证记录、其原始证据和版本身份，没有无故重复已经通过的编译检查。最终源码 SHA 仍为本报告首列值。

## 验证边界

本结论只覆盖所列版本与目标，不涵盖未实现的后续第二章目标，不声称已对整个既有形式化项目重新做全面数学审稿。证明可信度仍以固定 Lean 内核、既有标准公理和既有依赖为基础。审查未执行提交或推送，也未修改源码；是否存在其他主体的提交/推送行为未作版本库操作历史审计。
