# §1.3 辛配对任务：独立审查报告

日期：2026-10-20。任务：`symplectic-pairing-20261020`。
审查者未参与起草，以隔离上下文接收原始／最终文件、客观要求和必要参考资料；
未递归委派，也未修改候选源码。本报告依据源码、原文及审查者实际运行的检验形成结论。

## 版本与范围

项目为 `/Users/zheli/科研/AI4MATH/Char2Theta`。本报告固定以下版本：

| 对象 | SHA-256 |
|---|---|
| 原始快照指纹 `review/char2theta_pairing_20261020/original.sha256.json` | `2081b863999f6802013d149ca118a1b89b4e75b0d4ee4098a8a7a44bef2bd4e4` |
| 候选清单 `docs/tasks/symplectic-pairing/DELIVERY.sha256.json` | `c24de68c3745fdfec32b3d72cb5a49122061b4cbdd9dcfc5d496a80cd1daf716` |
| 外部冻结基线 `review/char2theta_pairing_20261020/trusted-v2/baseline.json` | `b9f8db039c256c34980f59a6271b865c6d43aee978222b1c77f4a4ccc0fdd493` |
| 最终 `Char2Theta/Section1/DyadicLatticeModel.lean` | `90acc4d293c300a3258a64d4d367881b0ba9e31ff9fa4e26de436bdac8e0aff9` |
| 原文 `docs/Char2Theta.pdf` | `72b87df00a4f1026d83162ae55318ec7918fc45fd164556b5bdcb7086c8cfddc` |

上述 `review/` 路径相对于项目的父目录。已重新计算原始快照全部 227 项和候选清单全部
230 项的哈希，全部匹配。候选清单固定源码、配置、任务计划和使用示例；运行日志、
`VALIDATION.json` 和本报告不在该清单内。所检查 `VALIDATION.json` 的哈希为
`a85e72948aafaa981edc0dcf945f471fbef1548d1928799915c27776f1323f7d`。

实质审查聚焦新增三个定义及四个定理
（`DyadicLatticeModel.lean:44–105`），并阅读完整所在文件、已有 `W`、`pairing`、`K`
及后续同余子群／格模型的上下文；比较实际原始快照与最终文件，而非使用 Git HEAD。
同时核对 README、任务板、任务配置、PLAN、Checks、冻结 checker 与原有审计。
原文第 2–4 页已独立提取文字并渲染目视检查，核心依据是第 3 页 §1.3。

## 总体结论与发现

**本任务审查通过。在上述版本及审查范围内，未发现确认的数学、证明、陈述保护或
文档范围错误。** 四个冻结目标均已完成，原文配对与矩阵群的对应、两方向等价及作用
乘法次序正确；一般交换环及秩零的适用性成立。

按严重性检查后，阻断、主要和次要确认问题均无，故没有待修复条目或修复后复核项。
没有需另行调查的具体数学疑虑，也未为凑数列出可选风格修改。未验证事项及范围限制
在下文单独说明。本结论不把本轮接口计为 metaplectic 二重覆盖、规范提升、完整
Heisenberg 辛群作用、完整 Weil 表示或 `τ_L` 的构造。

## 数学与范围核对

1. **选题与依赖层。** 原始 README 已明确指出原配对与现有矩阵群作用之间缺少连接，
   原有 `W`、`pairing`、`K` 与固定 mathlib 足以证明此接口，不需要尚未完成的局部表示
   理论。它确处于没有新增未证明前提的基础层。积分格包含打包和二维各向异性例外的
   群等式也在同层；PLAN:19–28 如实承认并列候选，按局部理论后续用途排序，没有
   声称唯一最小。任务板继续将覆盖、Weil 表示与 `τ_L` 保留为 backlog，范围准确。

2. **原文、坐标和符号。** PDF 第 3 页给出
   `⟨(x,y),(x′,y′)⟩ = x·y′ − x′·y` 与 `K = Sp(L)`。
   `symplecticBasis` 使用两个函数基的乘积，`Sum.inl` 对应 `x`，`Sum.inr` 对应 `y`。
   固定 mathlib 的 `SymplecticGroup.lean:58–59` 定义
   `J = [[0,-I],[I,0]]`，故本配对的矩阵确为 `-J = [[0,I],[-I,0]]`。
   `pairingForm_apply` 展开有限和验证这一等式；没有更改原配对、交换两个坐标或借助
   特征二消去符号。整数秩一的两种有序基向量取值分别为 `1`、`-1`，与原文一致。

3. **等价条件两方向。** `preserves_pairing_iff_matrix` 的输入是任意线性自映射 `l`，
   未预设可逆性或保配对性。令其矩阵为 `A`；双线性型复合的矩阵公式给出
   `Aᵀ(-J)A`。正向先由逐点保配对得到双线性型相等，再取矩阵并消去负号；反向使用
   矩阵表示的单射性恢复双线性型相等。最终条件为 `AᵀJA=J`，通过固定 mathlib
   `SymplecticGroup.mem_iff'` 与现有 `K` 的 `AJAᵀ=J` 定义等价。
   这一步复用了 mathlib 在交换环上的证明，没有偷偷引入域或可逆性假设。

4. **一般性与边界。** 四个最终类型只假设 `[CommRing O]`，`n` 为任意自然数；
   无 `Nontrivial O`、非零秩、特征限制或 `2` 可逆条件。证明只使用坐标基、有限和、
   双线性型矩阵表示及加法逆元，负号消去对特征二同样成立。`n=0` 时坐标与矩阵指标
   为空，配对为零，结论仍成立。除交付的秩零、`ZMod 2`、`ZMod 4` 示例外，审查者
   另行编译了任意交换环的秩零等价及零环 `ZMod 1`、秩三的实例，均通过。

5. **作用及乘法次序。** `symplecticAction` 是矩阵子群包含与
   `Matrix.toLinAlgEquiv` 的乘法幺半群同态复合；因此
   `a(g*h)v = a(g)(a(h)v)`，单位作用为恒等。没有使用会反转次序的函数拉回。
   `symplecticAction_matrix` 确认作用矩阵就是 `g.val`，末一定理据等价条件与
   `g.property` 推出保配对。虽然输出使用 `Module.End`，群逆元的像给出作用的双侧
   逆；审查者独立编译了任意交换环上的逆元作用律。

6. **文档连续性。** 新接口紧接已有 `K`，位于约化映射和同余子群之前，符合依赖顺序；
   记号、显式假设及英文声明注释延续原文件风格。README 的修改仅更新本轮范围、覆盖
   表、符号连接及报告指引；PLAN 区分形式化与证明阶段。新增陈述和证明没有重复改写
   既有数学内容，篇幅与四个目标相称。原有条件性格表示接口仍明确要求环境表示等
   输入，没有被本轮接口升级为实际 `τ_L`。

## 陈述、定义及既有工作的保护

相对原始快照，原有文件仅有以下差异：`DyadicLatticeModel.lean` 增加一项双线性型
矩阵导入及本轮七个声明，README 更新上述对应说明，任务板登记本任务及依赖。
其余原始清单项目全部逐字节一致，原有 Lean 声明未被改写或删除。新增清单项目为
任务配置、PLAN 和 Checks。工具链、依赖锁、原有 `Audit.lean`、checker、LSP 配置、
项目 skill 与 vendored 工作流均与原始快照一致。

相对 `trusted-v2/source/` 的冻结内容，只有 `DyadicLatticeModel.lean` 不同；差异恰为
任务配置列出的四个 theorem 中将 `sorry` 替换为证明。三个新增定义、四个声明的类型、
全部上下文及受保护文件均未在证明阶段变化。审查者既阅读了该差异，也运行冻结
checker 验证 Lean 语法树提取的证明体骨架和最终 elaborated 类型。旧基线未被覆盖。

## 实际验证证据

审查者从项目根目录运行以下完整验收，退出码为 0：

```sh
python3 /Users/zheli/科研/AI4MATH/review/char2theta_pairing_20261020/trusted-v2/checker.py check --root /Users/zheli/科研/AI4MATH/Char2Theta --state /Users/zheli/科研/AI4MATH/review/char2theta_pairing_20261020/trusted-v2
```

独立运行记录：
`/Users/zheli/科研/AI4MATH/review/char2theta_pairing_20261020/trusted-v2/runs/20261020-195623-aad49521/result.json`，
状态为 `VERIFIED`。其中合同检查、8 个交付模块的静态覆盖、`lake build`、4 个目标的
最终环境及类型覆盖、原有公理审计均成功且未超时。审计实际遍历 **1341** 个项目声明，
包括私有和生成声明，仅允许 `propext`、`Classical.choice`、`Quot.sound`。

此外独立运行并通过：

- `lake env lean Char2Theta/Section1/DyadicLatticeModel.lean`：实际重新 elaboration
  核心文件，无错误或警告。
- `lake env lean docs/tasks/symplectic-pairing/Checks.lean`：9 个示例通过，涵盖整数
  配对符号、`J` 的坐标作用、单位／乘法律、秩零、特征二、模四及不保配对的反例；
  四个目标的 `#print axioms` 均仅列出上述三个标准公理。
- 临时文件 `/private/tmp/char2theta-pairing-review-20261020/IndependentChecks.lean`：
  任意交换环的逆元作用律、任意交换环秩零及零环秩三，共 3 个补充示例通过。

实际工具版本为 Lean `4.32.0`，mathlib 检出提交为
`81a5d257c8e410db227a6665ed08f64fea08e997`，与锁定配置相符。
历史负向审计记录 `trusted-v2/runs/20261020-194747-dac5a1dc/result.json` 确实因
`sorryAx` 被拒绝；此项查阅的是已有记录，审查者没有重放该含 `sorry` 骨架。
LSP 诊断记录显示完整返回且无诊断；审查者的独立验收采用上述 Lean CLI，并未重新
建立实时 LSP 会话。

## 未验证事项与限制

本次实质审查覆盖新增接口及其相关上下文，没有重新逐条审查全部既有分析和表示理论
证明；对既有声明进行了文件保留核对及全项目构建／公理检查。构建复用现有依赖缓存，
未从空缓存重建 Lean 或 mathlib，也未实施针对恶意候选代码的操作系统隔离。
外部快照的保管与创建先后采用现有文件证据；哈希与冻结合同证明本次所核对版本的
一致性，不构成独立的时间戳认证。上述限制不影响本轮四个目标在所列固定环境中已
编译、已审计及原文语义已核对的结论。
