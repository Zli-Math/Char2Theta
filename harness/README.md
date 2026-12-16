# Char2Theta 证明 harness

项目使用固定版本 lean4-skills 4.11.3、Lean LSP MCP 0.31.0 和项目级验收程序。
Lean 4.32.0、Mathlib 提交及 `Audit.lean` 保持原样；没有安装全局插件。

[设计与调查依据](../docs/harness/DESIGN.md)解释如何按论文分项核对类型转换、冻结陈述并判定交付，以定理 3.2 的群阶为例。

## 日常入口

在本项目打开 Codex，使用项目 skill `char2theta-proof`。项目 MCP 配置在
`.codex/config.toml`；从终端可用下面的入口显式携带同一配置：

```bash
cd /Users/zheli/科研/AI4MATH/Char2Theta
python3 scripts/codex-proof.py
```

`python3 scripts/codex-proof.py mcp get lean-lsp --json` 核对该配置。当前 Codex CLI 的
裸 `codex mcp get` 未读取本项目配置，故提供显式入口；不修改用户全局配置。桌面端需在
Char2Theta 项目中重新加载 MCP 或启动新任务，既有父目录聊天不会因此自动增加工具。

先决条件是现有 `elan/lake`、Python 3.12、`uv` 和 Codex。LSP 启动器使用 `uv.lock`
及本地缓存，固定依赖版本，不升级 Lean。第一次安装 Python 依赖需要网络。

## 项目检查

```bash
bash scripts/check.sh
```

它读取本机忽略文件 `.harness/active.json` 中的外部任务目录，并调用其中冻结的
`checker.py`。顺序是：

1. 检查源码清单、声明／定义／上下文及受保护配置。
2. 用 Lean 头部解析器检查源文件与实际 import 图，每个交付模块必须可从总入口到达。
3. 执行 `lake build` 更新候选依赖和模块。
4. 在更新后的环境中检查交付模块、目标全名、所属模块与 elaboration 后的类型。
5. 用候选构建运行可信快照中的 `harness/SourceContracts.lean`。它从总入口导入结果，按原文的域、导子、正秩条件和具体公式调用定理；警告（含占位证明）使该文件验收失败。
6. 运行快照中的原有 `Audit.lean`，检查全部已导入项目声明的传递公理依赖。

原文 PDF 与这份检查文件在每个新任务中自动保护。`init` 在写入基线或切换活动任务前
先运行相同检查；若数学源码和它自己的定理一起改成另一种约定，仍须通过已审的公式。
单独运行 `--stage environment`、`--stage semantics` 和 `--stage audit` 都会先构建当前候选，再检查构建后的类型、原文公式或公理。
历史快照使用各自的 checker。原文或检查文件换版时，需对照原页审查相应公式再建新快照。

退出码 0 且状态 `VERIFIED` 表示上述机械检查全部通过；退出码 1 表示拒绝，2 表示
超时等未完成。单独的 `--stage` 只用于定位问题，成功状态为 `STAGE_PASSED`。
每次运行的命令、退出码、输出和结果 JSON 保存在外部任务目录的 `runs/` 下。
单个命令默认限时 600 秒。如果底层模块连带重编译，按运行日志判断进度，可在新的外部目录用 `init --timeout 1500` 建立交付快照。未完成的快照会保留，活动指针只在初始化成功后切换。

外层执行器应显式使用自己保管的状态目录及程序：

```bash
python3 /absolute/trusted-state/checker.py check \
  --root /Users/zheli/科研/AI4MATH/Char2Theta \
  --state /absolute/trusted-state
```

`.harness/active.json` 是便利指针，不是信任根。基线和程序快照必须在候选项目之外，
已有目录拒绝覆盖。快照由调用方保管；同一系统账号仍可写的目录不构成恶意代码沙箱。
CI 或隔离 writer 应限制其对可信目录的写权限，并从可信版本调用 checker。

## 新证明任务

先完成形式化阶段，核对原文对象、记号、假设和结论。新增模块必须由总入口导入；
可用临时 `sorry` 构建声明骨架，但不能据此报告证明完成。

然后创建任务 JSON。以下字段是 checker 的实际输入格式，目标需换成已构建的声明：

```json
{
  "schema": "char2theta-task/v1",
  "id": "my-proof",
  "mode": "prove",
  "root_module": "Char2Theta",
  "source_dir": "Char2Theta",
  "root_file": "Char2Theta.lean",
  "targets": [
    {"name": "Char2Theta.MyNamespace.my_theorem", "module": "Char2Theta.Section1.MyModule"}
  ],
  "editable_proofs": [
    {"file": "Char2Theta/Section1/MyModule.lean", "declaration": "my_theorem"}
  ],
  "protected_files": [
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "Audit.lean", "AGENTS.md",
    "scripts/check.sh", "scripts/harness.py", "harness/Inspect.lean", "harness/tasks/my-proof.json",
    "harness/vendor/lean4-skills.lock.json", "harness/lsp/pyproject.toml", "harness/lsp/uv.lock",
    "scripts/lean-lsp.sh", "scripts/lean4-tool.sh", "scripts/codex-proof.py",
    ".codex/config.toml", ".agents/skills/char2theta-proof/SKILL.md"
  ]
}
```

`targets.name` 是环境中的完整名称；`editable_proofs.declaration` 是该源文件中唯一的
theorem/lemma 源码名字，例如 `my_theorem`。同名或无法可靠解析的声明会被拒绝。
默认保护全部项目源码，只为明确列出的证明体开口；`:=`、声明头、其他证明、定义、
导入、命名空间、变量、实例、记号、属性和选项保留原始字节。源位置按 UTF-8 字节处理。
解析器会恢复命名空间、section、变量和常见局部记号的上下文；不支持的语法失败时
不会退回正则识别或跳过保护。

```bash
python3 scripts/harness.py init \
  --task harness/tasks/my-proof.json \
  --state /absolute/new-trusted-state --activate
```

`init` 先核对覆盖、构建，再记录陈述类型和源码；它只表示建立基线，不表示证明通过。
若 README 或清单已受保护，冻结前可链接任务记录并把实时状态放在记录中；验收后如需改写受保护的覆盖说明，保留本次证明快照，另建交付快照。

之后仅修改指定证明体，使用 LSP 搜索／试验／诊断并运行完整检查。若需新增 helper、
定义或修改陈述，返回形式化阶段，核对变更后另建任务快照；不得重新记录漂移来掩盖改题。

当前 `project-integrity.json` 是没有可编辑证明体的完整性任务。数学后续任务记录在
`harness/tasks.json` 的 backlog 中，不计入本次基础设施任务的完成状态。

### 不引入占位公理的定理头冻结

`init --freeze-headers` 用于单个证明模块。在同一个 `prove` 清单中依次列出全部正式定理，每个待证证明体写为 `by done`。初始快照保存原始源文件、经 Lean 精化的完整命题和零完成进度。此时依赖模块经过构建，待证命题仅作为单独目录中的命题定义接受类型检查，原定理名不可用。

逐条替换证明体并运行 `bash scripts/check.sh --stage progress`。每次在独立目录编译当前前缀，核对所有定理的类型和公理，并保存当时的实际源码。完整验收始终对实际项目运行 `lake build`、冻结原文用例及 `Audit.lean`。未完成的定理不能通过此验收。已有任务继续使用各自冻结的 checker。

## 接续活动证明

旧快照继续使用各自冻结的检查器；早期版本没有 progress 阶段。新证明任务按本页重新初始化，历史基线保持原样。

运行 `bash scripts/check.sh --stage progress`。入口使用活动的外部快照，验证陈述与上下文、构建当前源码，再向 Lean 请求每个可编辑定理的实际类型、传递公理、直接引用的项目引理和被冻结的声明说明。首次 `init`、每次 progress 以及证明任务的完整验收会自动写入本次运行目录与外部状态目录的 `progress.json`。新 writer 启动时必须刷新一次，不依赖聊天或手写进度。

`next` 取冻结清单中第一条尚未通过公理检查的定理。传递含 `sorryAx` 的证明记作 pending，出现其他额外公理记作 blocked。直接引用仅列项目 theorem；原文和证明思路分别来自冻结清单说明及声明文档，不是额外公理。恢复检查失败时使用本次诊断修复源码，再刷新。`PROOFS_CHECKED` 只描述任务中的证明，交付要求完整验收的 `VERIFIED` 和独立审查。

## 工作流与审查

按“确定范围 → 冻结 → 搜索／证明 → 自审 → 机械检查 → 独立审查 → 修复复核”推进。
固定的上游 skill、命令和 helpers 在 `harness/vendor/lean4-skills`，来源及逐文件哈希在
相邻 lock JSON，许可证随附。原工作区里的旧副本未被改动。

辅助工具示例：

```bash
bash scripts/lean4-tool.sh lean4-skills-sorry-analyzer Char2Theta --format=summary
```

通过项目 wrapper 调用会关闭 Python 字节码缓存写入，保持固定工具清单不变。直接调用
上游 Python 文件可能生成 `__pycache__`，会被完整性检查拒绝；日常统一使用此入口。

上游自动提交、inline 公理扫描和内部 review 不替代项目的提交策略、原有环境审计及
隔离上下文独立审查。数学覆盖和原文忠实性仍需审查，机械通过不代表论文全篇完成。

## 验证与已知边界

```bash
python3 -m unittest discover -s tests -v
UV_CACHE_DIR="$PWD/.harness/cache/uv" uv run --project harness/lsp --locked python scripts/smoke_lsp.py
```

前一命令创建独立的真实 Lean 项目，覆盖正常证明体替换、UTF-8 位置、增加假设、改定义、
改上下文、改未授权证明、移除导入、新增未导入模块、删除目标、改变实际类型、`sorry`、
额外公理、验收文件篡改、符号链接和无效语法；不修改本项目数学源码。
源码和 vendored 工具清单均拒绝符号链接文件及子目录，目录链接反例经过完整验收入口测试。
另以受控的慢进程检查超时退出码、未完成状态及命令记录。
helper 回归用例实际调用 `run-persist --help`，核对调用前后 vendor 清单相同且冻结契约通过。

后一命令测试 MCP 握手、工具发现、正常诊断、真实 goal 和错误证明诊断。上游 0.31.0
在 stdio 关闭时可能输出 asyncio 传输清理警告；已测功能和退出状态单独记录，不据此
宣称上游清理逻辑已经修复。测试摘要与独立审查报告在 `docs/harness/`。

验收使用现有依赖缓存，没有从零重建 Mathlib，也不提供对恶意 Lean 元程序或同账号
篡改可信状态的隔离保证。任务冻结和检查运行期间保持单一 writer；新增声明的数学
含义必须在冻结前与原文核对。
