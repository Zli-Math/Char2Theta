# §1.3 导出投影满射与核归约：独立审查

## 版本、范围与结论

日期：2026-10-21；状态：最终交付清单复核完成。审查对象为候选快照 `metaplectic-surjectivity-20261021/candidate`，
与同目录 `original` 比较；冻结契约为 `trusted-v4`。

- `Char2Theta/Section1/DyadicWeil.lean` SHA-256：
  `4eae6ef2a0802a70a16d5d1fbde3ff0a2531d37d5251f80eb13de3bf7d20f819`。
- 8 个项目 Lean 源文件的集合哈希：
  `5d3db0eb7c2ecd8067dc1c15acaaf61f9fb82ba877270dfb07f5ebf72f82aba0`。
  算法及逐文件哈希记录在 `independent-evidence/version.json`。
- 最终交付清单 `DELIVERY.sha256.json`：335 项；SHA-256：
  `d8b3076119577a76c2077d04a7f658fec9b88901ae67471617031d9c31f9070b`。
  已独立重算每项哈希并检查集合完整性；仅排除清单自身、本报告与
  `.git/.lake/.harness/.venv/__pycache__`。最终数学源码、README、任务清单和两套
  语义检查与受审版本一致。
- 范围：新增导入、模块导读、DyadicWeil 第 2681–3226 行的 29 项目标及其完整上下文；
  README 覆盖说明、任务清单和补充 `Checks.lean`；原文 PDF 第 3–4 页的导子、辛配对、
  Heisenberg 与 Fourier 约定。

**结论：本轮声明的满射性与核归约通过独立审查；未发现确认的数学错误、遗漏假设、
定义替换、公理漏洞或阻塞交付的问题。** 完整冻结 checker 返回 `VERIFIED`，
29 个目标的最终类型匹配，1528 个项目声明仅依赖标准公理。
这不等于完成核恰为 `{±1}`、二重 metaplectic 覆盖或原文规范提升的识别。

审查者未参与起草，使用隔离上下文，未读取其他聊天、既往 REVIEW 报告或 writer-evidence，
也未委派复审。冻结 PLAN 中的目标与形式化条件用于范围核对，历史验收文字未作为证据。

## 验证方式与证据

1. 在新目录 `/private/tmp/char2theta-independent-review-20261021/project` 复制源码，
   不复制候选项目 `.lake/build`，仅复用 pinned `.lake/packages`。
   先从源码执行 `lake build`，退出 0；独立生成的编译器命令及输出路径保存在
   `independent-evidence/cold-build-traces/`。
   早期一次工作目录误设的候选构建及混用输出日志已弃用，不计作独立证据。
2. 复制 `trusted-v4` 到独立状态目录，只改 `baseline.root`。
   JSON 其余字段一致，216 个冻结 source 文件均与基线 SHA-256 匹配，checker、Inspect、
   Audit 字节不变。随后直接执行复制后的冻结 `checker.py check`，没有使用候选入口脚本。
   全部阶段退出 0，记录在 `independent-evidence/checker-run/` 和 `checker.log`。
3. 对全部 29 目标执行 `#check @...` 与 `#print axioms`；最终类型和公理输出见
   `types-and-axioms.log`，复现源码为 `TypesAndAxioms.lean`。
   明确检查了 `hupper`、`hlower`、`hψ` 未被 section 自动省略，最终满射性没有
   Stone–von Neumann、生成性、不可约性或核阶数作为额外输入。
4. 自行编写并编译 `IndependentChecks.lean`；另外独立编译最终 `Checks.lean`，均退出 0。
   检查涵盖：原对象定义相等、向原完整群的无额外前提提升、投影同一纤维与算子商的
   中心化子条件、核映射的真实算子、零维满射与忠实性、秩一辛群非平凡、二维短根相位
   系数 `2` 与剪切系数 `1`、下根负二次型的符号，以及特征二的纯代数生成实例。
   `Checks.lean` 另检验完整 L² 协变、交换子因子 `2`、环境核含四阶标量及商同构相容性。
5. 原 `DyadicWeil.lean` 从 `set_option autoImplicit false` 到原文件结尾的全部字节，
   在候选中原样保留；其他 7 个项目源文件哈希不变。因而 `K`、实际 L² 空间、
   `localIntertwinerGroup`、真正的 `commutator`、两条投影及先前证明均未被替换。
6. Mathlib 工作树干净，HEAD 为锁定的 `81a5d257c8e410db227a6665ed08f64fea08e997`。
   sorry 扫描为 0；人工检查新增源码未使用自定义 axiom、`native_decide` 或内部 private 名。
   没有 Lean LSP 工具可用，故使用 `lake env lean` 降级路径；未升级依赖。
7. 安装状态 `delivery-state-v4` 与 `trusted-v4` 的 219 个可信/冻结文件字节一致；
   baseline 唯一差异是 root 改到 `/Users/zheli/科研/AI4MATH/Char2Theta`。
   此项验证状态可迁移性，不代表已对安装后的工作目录执行最终验收。
8. 最终 `VALIDATION.md` 的数学范围、29 项目标、8 模块、1528 声明及验证限制与
   独立结果一致；写回后的验收属于其中列明的后续操作。作者 LSP 诊断、早期基线
   运行历史及临时客户端关闭过程未由本审查复核，也未作为独立通过的依据。

## 实质审查

**完整辛群生成与满射性（2698–2988）。** 对称 pivot 的横截性由辛矩阵可逆性得到，
对称关系来自原辛条件。Schur 分解中的 `CA⁻¹` 与 `A⁻¹B` 均已证明对称；一般可逆
对角块经 mathlib transvection 归纳归约为对称块。pivot 采用 pinned Mathlib 的公开
秩标准形，私有引理的相关论证有来源说明。生成定理针对任意域及包含全部对称上下
剪切的子幺半群；最终将其应用到实际导出投影的矩阵像，再由 subtype ext 回到原
`K F n`。余域既非投影像，也非另定义的生成子群。

**归一化（2903–2955）。** `S.toBilin'.toQuadraticMap` 的 associated bilinear form
是 `S`，并非 `2S`；相位交叉项自然为 `2txy`。Weyl 矩阵为正 Fourier 核约定下的
`[0,1;-1,0]`。既有负根定义共轭后得到负下块，因此用负二次型产生正下块，符号一致。

**核与忠实性（3008–3224）。** 导子条件推出特征非平凡；域上的缩放和辛配对非退化
使 `ψ(2⟨v,w⟩)=1` 对所有 `w` 成立时只能有 `v=0`。
中心 Schrödinger 算子的刻画使用明确的非零 L² delta 向量，避免把零空间中的标量
等式误作字符等式。交换子因子是原 cocycle 所要求的 `2`。
因此 Schrödinger 核恰为零标签且中心字符值为 1，没有错误地把点态字符核写成 `4𝒪`。
算子确定辛矩阵的论证只需标签分离。环境核同构到整个酉中心化子，而导出核对应其与
实际导出算子像的交；第一同构定理的商仍使用实际核。

**边界与范围。** 满射性、忠实性和核归约均未要求 `n>0`，独立实例检查确认 `n=0`
可直接使用。原文的二重覆盖要求 `n≥1`，不能从这些零维也成立的结论推出二元核。
README 和任务清单准确保留了这一未完成范围。新增段落沿用既有数学记号和英文
声明说明，推导次序清楚，未发现影响严谨性的冗余。

## 按严重性列出的发现

### 确认错误

无。没有需要修改数学源码的确认问题。

### 未验证疑虑

没有具体的未解决正确性疑虑。下述边界是尚未完成的工作，而非已证结论的疑点。

### 可选改善（非阻塞）

- **文档导航，低优先级；DyadicWeil.lean:2480。** 原有 `localIntertwinerDerived`
  docstring 仍写 “pending the twofold-kernel and surjectivity theorems”，而本轮第 2958 行
  已证明满射。该旧文字按冻结契约原样保留，模块导读和新增章节已给出准确现状。
  影响限于从定义处开始阅读时的导航；未来允许更新该 docstring 时，可改为引用
  `derivedIntertwinerProjection_surjective` 并仅保留二重核待证说明。无需为本次审查
  修改原定义或重新冻结数学陈述。

Mathlib 风格层按 `other-lean` / `intent.source=default` 作为建议执行；未发现需要为
上游风格而改变本项目 API、假设、实例或导入结构的问题。

## 未完成项与验证界限

尚未证明整个 Schrödinger 酉中心化子为标量群、导出核标量的阶数限制及非平凡核元存在，
因此核恰为 `{±1}`、原文 `Mp(W)`、全部规范提升识别、完整 Weil 表示和 `τ_L` 仍未完成。
目前商同构与满射性是群论结论，未补上二重覆盖的拓扑性质。

本审查从源码重建项目，未从零重建 Mathlib 或重新证明所有既有解析引理；信任 pinned
依赖的编译缓存及 Lean 内核。冻结 checker 的完整通过不构成对同账号恶意修改或恶意
元程序的安全隔离保证。最终交付清单已核对；安装后工作目录验收由主 agent 执行。
任何数学源码变化都需复核受影响上下文并更新本报告。
