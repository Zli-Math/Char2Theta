# Char2Theta 证明 harness 独立审查

审查日期：2026-10-20。审查者为未参与起草的独立 reviewer，使用隔离上下文；未读取起草对话、其他聊天、作者自评或对话总结，未继续委派。仅修改本报告，补充实验在临时 Lean 项目中进行，未改动项目数学源码。

## 候选版本与范围

最终候选由 `docs/harness/DELIVERY.sha256.json` 标识，其 SHA-256 为
`2081b863999f6802013d149ca118a1b89b4e75b0d4ee4098a8a7a44bef2bd4e4`；
复核时其中 227 个文件指纹全部匹配。初审候选的清单 SHA-256 为
`332b814b2de0a0245c4eef1550254a3823340e6a84e10c631e62e4ea77dfc86b`。
原始项目使用
`review/char2theta_harness_implementation_20261020/original` 及相邻
`original.sha256.json`（22 项全部核对匹配，清单 SHA-256 为
`b254537ee093a0cb2b5b3b923c85d51fad004b780d9ba92907c8820fede47bb3`）；
方案依据为 `review/lean_harness_20261020/方案.md`。

重点文件在最终候选中的 SHA-256 如下；初审问题中的源码位置明确指初审版本，修复位置另列。

| 文件 | SHA-256 |
|---|---|
| `AGENTS.md` | `da63d744d3549435633dbbbd3557dc6e735a5aa1bfb5b3e6161bbdfa54dbd976` |
| `.agents/skills/char2theta-proof/SKILL.md` | `0e5cd318fa08a175b3437c35a0f42d633b04f14fd2d21301eebe7b9b1ad8e6f8` |
| `.codex/config.toml` | `52b1f5f016f8633efc5e8775b2e206132650a7ed92705dfbf17cf6c46220311f` |
| `harness/README.md` | `a33b18baa441f10c360cdfaba9aae8354156bc1392bb214037793d97a2aceee3` |
| `harness/Inspect.lean` | `4363da3399d4b5a36af1677629c2507265f06e1141e1f26dbb2771051e92fa04` |
| `harness/tasks.json` | `ae32fa45f97b0f8cbbf77e5bbb43488b7b680bfa9bd4eadb64a0884a25b838f2` |
| `harness/tasks/project-integrity.json` | `b27c44cc149775fcaa501bf88aa2cc1590909ff1dbae657657f54784b883e9bc` |
| `scripts/harness.py` | `4b2204c077dc971257b9b86e2a6e7ba479b2593fa60e60c79217b9732ce46758` |
| `scripts/check.sh` | `750736b52c0c3d21979a63ebb9d5d448fda782a80b74f507542c13caa220dd96` |
| `scripts/codex-proof.py` | `e1aee337f29e4f2bd3ed4f9eedc0a74afab35113ffa6f63991accc0353636a0f` |
| `scripts/lean-lsp.sh` | `67d7049d9eb36f72f548db81bf485a6e45ab18347e285b7fef821c79d4ba4e4e` |
| `scripts/lean4-tool.sh` | `c494edf679d5779bc900f026536a054d25de104965cfe60355f0907b051b8995` |
| `scripts/smoke_lsp.py` | `19a5886a936d0d6427581bdc4d35edbefd3532c8e96a47fc054bb3273d9e76db` |
| `tests/test_harness.py` | `e8fb5f962e55d19b2d306cd892b4b511fd53f31254d41bd450f5aa452d2079d7` |
| `harness/lsp/pyproject.toml` | `53714b8c670148bca0ec8907c84765ffbb6bdb8fa7fae06faa113b88edcaac31` |
| `harness/lsp/uv.lock` | `86916b4e14f29e67f4349adc0820cc36cfeadc8ef6f4cd2bdf1ba553b32dcc19` |
| `harness/vendor/lean4-skills.lock.json` | `be84fbcc8046f7c60e2769ca14c63bbb4ea8ad9d62af8dd5e085e376e2d74af1` |

审查覆盖新增项目说明与 skill、MCP 配置及入口、任务格式与外部状态快照、陈述与上下文保护、静态和构建后的覆盖检查、公理审计调用、运行状态与日志、集成测试、固定依赖与上游调用边界。阅读新增内容在原项目中的上下文，核对记号、文档风格、冗余和完成范围。没有重新评审整篇数学项目或所有上游代码。

## 总体结论

主体实现符合方案的分层结构，真实正反例、完整项目检查和 Lean LSP 功能均可运行；工具链、既有公理审计和当前数学源码得到保留。初审确认的三项问题均已修复，并由本 reviewer 复核实现、受影响上下文及真实回归用例；最终 21 项集成测试全部通过。审查范围内没有待修复的确认问题，独立审查及修复复核完成。该结论不扩展到未开展的数学 backlog 或下列验证边界。

## 确认问题及修复复核

### P2：新增符号链接目录绕过交付源码清单及覆盖检查

- 位置：初审 `scripts/harness.py:139–151`，特别是第 147 行的 `directory.rglob("*.lean")`；相关调用为 `contract_check` 第 266 行和 `static_coverage` 第 159 行。
- 证据：在测试所用真实 Lean fixture 完成冻结后，创建外部目录并写入 `Unimported.lean`，再创建 `Char2Theta/Hidden` 指向它。`rglob("*.lean")` 只返回原有 `Char2Theta/Basic.lean`，没有返回目录链接内的文件；因此也不会调用 `project_path` 拒绝这个链接。使用冻结的 `checker.py check` 运行完整检查，实际输出为：

  ```text
  PASS contract
  PASS static-coverage (2 modules)
  PASS build
  PASS final-environment (2 targets)
  Audited 3 declarations from Char2Theta modules ...
  VERIFIED
  ```

- 影响：项目源码树新增了包含 Lean 源码的目录链接，却仍报告源码清单及全部交付模块覆盖通过。原有已冻结目标未因此被证伪，但“新增未导入交付源码应被发现或拒绝”的保证存在缺口。这是文件枚举问题，不以抵御恶意 Lean 元程序或提供 OS 沙箱为前提。
- 建议：枚举交付源码时，显式发现并拒绝源码目录下的符号链接目录，不仅检查已经匹配 `*.lean` 的文件；对 vendored workflow 清单采用相同原则。增加冻结后新增目录链接的完整检查反例，要求返回拒绝，且不得到达 `VERIFIED`。
- 最终复核：已修复。`scripts/harness.py:146–167` 使用共享的 `inventory_files`，先遍历并拒绝链接，再筛选源码；第 260–261、295–296 行使创建基线和检查 vendor 使用同一机制。`tests/test_harness.py:155–173` 的源码和 vendor 目录链接反例从完整验收入口执行，独立重跑均得到拒绝；原有文件链接用例仍通过。

### P2：正常调用上游 helper 后产生 Python 缓存，随后验收错误拒绝

- 位置：初审 `scripts/lean4-tool.sh:1–11`；与 `scripts/harness.py:244–247、276–281` 的严格 vendor 文件清单检查相互作用。
- 证据：在隔离临时副本建立同内容的 vendor 契约，先运行 `contract_check` 得到 `PASS contract`。随后通过项目 wrapper 运行 `lean4-skills-run-persist --help`，命令退出码 0，正常 Python 导入生成了 `lib/scripts/__pycache__/run_contract_validate.cpython-312.pyc` 和 `run_reuse.cpython-312.pyc`。再次检查同一契约实际拒绝为 `Vendored workflow inventory changed`。实验未修改 helper 源码或项目数学文件。
- 影响：项目支持的正常 helper 调用就可能使固定工作流的清单与锁不匹配；冻结前使用会阻止建立基线，冻结后使用会阻止最终验收。这会破坏实际工作流可用性，而此前仅测试无本地模块导入的 sorry 分析器没有覆盖该路径。
- 建议：项目 helper 入口显式禁用 Python 字节码写入，例如设置 `PYTHONDONTWRITEBYTECODE=1`，保持上游字节和严格清单不变；增加会导入本地 Python 模块的 wrapper smoke，确认运行后 vendor 清单仍相同。避免通过宽泛忽略文件来放松既有固定内容检查。
- 最终复核：已修复。`scripts/lean4-tool.sh:11` 导出 `PYTHONDONTWRITEBYTECODE=1`；`harness/README.md:117–118` 说明入口与直接调用边界。独立重跑 `tests/test_harness.py:175–204`：创建含真实 vendor 的冻结任务，清除测试进程中可能继承的该变量，经 wrapper 执行真实 `run-persist --help`，退出码 0、文件清单完全相同，原冻结契约返回 `STAGE_PASSED`。上游文件字节及 lock 未改动。

### P3：超时分支未保存发生超时的命令事件

- 位置：初审 `scripts/harness.py:106–120`；第 111–115 行在第 118 行追加事件之前抛出 `Incomplete`。相应文档承诺位于 `harness/README.md:38–40`。
- 证据：以 `Runner(..., timeout=1)` 执行受控命令 `python3 -c 'import time; print("started", flush=True); time.sleep(3)'`，异常处理后生成的结果为：

  ```json
  {"status":"INCOMPLETE","events":[],"error":"timeout-probe: timed out; verification is incomplete"}
  ```

  `00-timeout-probe.log` 保存了 `started`，但 `result.json` 中没有该命令、终止退出码或结构化超时字段。
- 影响：没有误报成功，未完成状态正确；然而超时这一关键失败路径不能按文档追溯实际执行命令及终止状态，运行证据不完整。
- 建议：终止并回收进程后，在抛出 `Incomplete` 前保存命令事件、实际退出码及超时标志，并增加受控超时测试核对结果 JSON 和输出日志。
- 最终复核：已修复。`scripts/harness.py:111–125` 在超时回收进程后追加事件，正常事件也明确 `timed_out=false`。独立重跑 `tests/test_harness.py:213–235`，公共 CLI 返回退出码 2、`INCOMPLETE`，并记录命令、实际终止码和超时参数；另行重复原打印后超时实验，实际得到 `exit_code=-9`、`timed_out=true`、`timeout_seconds=1`，输出日志保留 `started`。

## 已核对的实现与实际验证

1. 原始快照共 22 个文件；与初审候选逐字节比较，只有 `.gitignore` 和 `scripts/check.sh` 不同。7 个数学模块、总入口、README、既有数学审查材料、Lean/Mathlib 锁及 `Audit.lean` 未被本次 harness 改写。不能用 Git HEAD 替代这份包含原有未提交内容的原始快照。
2. 源码契约保留证明体以外的字节，包括声明头、定义和上下文；证明位置来自 Lean 语法树并按 UTF-8 字节处理。无法解析的输入拒绝，没有正则降级。最终类型另从构建后环境比较；这些机制不能自动核对论文语义。
3. 冻结任务和验收程序保存在项目外，旧状态目录拒绝覆盖；检查使用嵌入基线的任务和冻结程序。完整执行顺序确为契约、静态覆盖、`lake build`、最终环境与类型、原有公理审计。单阶段成功使用 `STAGE_PASSED`，与 `VERIFIED` 区分。便利指针和候选入口不构成信任根，文档明确要求外层直接调用可信快照。
4. reviewer 初审独立重跑原 17 项测试全部通过；最终复核再运行 `python3 -m unittest discover -s tests -v`：21 项全部通过，耗时 63.178 秒。覆盖真实证明体替换、Unicode 偏移、增加假设、改定义/上下文/其他证明、移除导入、新增未导入文件、删除目标、改变实际类型、`sorry`、额外公理、验收文件篡改、文件和目录链接、解析失败、受控超时及真实 helper 清单保持。环境或公理的单阶段测试只证明各自功能，不作为整体通过证据。
5. reviewer 初审独立重跑 `bash scripts/check.sh` 完整通过；最终复核直接调用 `trusted-v6/checker.py check --root ... --state ...`：退出码 0，`VERIFIED`，8 个模块、5 个目标，审计 1324 个声明。最终独立运行记录为 `review/char2theta_harness_implementation_20261020/trusted-v6/runs/20261020-193805-d06b0fe7/result.json`。最终基线的契约、`checker.py`、`Inspect.lean`、`Audit.lean` 均与交付候选对应内容一致。该数量是观测值，不是将来的固定验收数量。
6. reviewer 独立重跑 LSP smoke：退出码 0，MCP 初始化、22 个工具发现、正确证明诊断、真实 goal 和错误证明诊断均通过。观察到已有文档披露的 asyncio stdio 关闭清理警告；本次没有证明上游清理逻辑得到修复。
7. `python3 scripts/codex-proof.py mcp get lean-lsp --json` 实际显示启用的 stdio 配置，路径、工作目录及超时值符合项目文件。`lean4-tool.sh` 的 sorry 分析器实际扫描 7 个模块并报告零 `sorry`，`lean4-skills-preflight --codex` 返回 0。项目 skill 具有明确本地路径和 wrapper 调用方式，覆盖上游的提交、golf 与独立审查策略，并说明非原生命令宿主的使用方式；没有把前置 hook 或提示词当成整体强制保护。
8. 从 [固定上游提交归档](https://codeload.github.com/cameronfreer/lean4-skills/tar.gz/b6243b85b9b0a0ddff5bb6773889044daf687f8e) 重新取得内容，归档 SHA-256 为 `c6c039ccace95b971f6c7522bd5ccc2bbf4a82a8df2a98728891dda54b9991f0`。逐一核对 lock 中 189 个文件，均与该提交一致；`LICENSE.upstream` 对应根许可证，`scripts/` 对应上游 `scripts -> lib/scripts` 的内容展开。固定版本为 lean4-skills 4.11.3 和 lean-lsp-mcp 0.31.0，LSP 使用 `uv run --locked`，没有升级原 Lean 工具链。
9. 项目说明仍区分既有形式化范围与 metaplectic 覆盖、完整 Weil 表示、`τ_L` backlog；新增说明的语言、记号和层级与项目相容，未发现需要另列的实质性风格或冗余问题。

## 未验证事项与边界

- 未重新审查全部数学证明、论文原文忠实性或未开展的数学 backlog；机械检查与数学完成范围、独立审查状态必须分别陈述。
- 使用现有依赖缓存，没有从空缓存重建 Mathlib；核对构建顺序和实际正反例，不主张穷尽 Lean 语法或覆盖所有依赖缓存损坏情形。
- 未启动收费模型验证完整长时证明循环，也未声称本聊天已热加载嵌套项目的 MCP/skill；实际测试的是显式 CLI 配置、上游 helpers 与真实 MCP 服务。桌面会话发现和长时间自动证明表现仍有运行环境边界。
- 未重新运行上游全部测试套件；上游只核对来源、逐文件固定、许可证和调用边界。
- 外部快照须由调用方保管。本次不验证同账号恶意篡改可信目录、任意 Lean 元程序或 OS 级隔离；这些边界已在项目文档说明。
- 三项确认问题均已完成独立修复复核，没有作为待处理问题保留；报告结论对应上列最终交付指纹。未以作者自评或单项检查代替独立审查及完整机械检查。
