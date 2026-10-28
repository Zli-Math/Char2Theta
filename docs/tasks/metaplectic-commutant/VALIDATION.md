# 中心化子标量性阶段验收

本批新增结果通过机械验收；§1.3 的二重核、具体二重覆盖及完整规范提升仍未完成。
范围与待证项见 [PLAN.md](PLAN.md)，独立审查见 [REVIEW.md](REVIEW.md)。

## 版本

- Lean 4.32.0；mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`。
- `DyadicWeil.lean` SHA-256：`ae5bd240ec84f277832ddc6ded4bde03ae019e7833c1711ed0e87e4a8c388835`。
- 新增 22 个任务目标，保留原有 8 个交付模块；没有新增 Lean 模块。
- v1、v2、v3 均保留。v3 修订见任务计划；未覆盖旧基线。

## 冻结程序全检

直接运行项目外 v3 `checker.py`，不以候选项目自己的成功声明验收。
原始结果：[VALIDATION.json](VALIDATION.json)。运行标识 `20261021-173706-7a848080`。

| 检查 | 结果 |
| --- | --- |
| 陈述、定义、上下文及受保护文件契约 | PASS |
| 源文件和导入覆盖 | PASS，8 模块 |
| `lake build` | PASS |
| 环境中的目标、所属模块和 elaboration 后的类型 | PASS，22 目标 |
| 原有 `Audit.lean` 的传递公理审计 | PASS，1570 声明 |
| 总体状态 | VERIFIED |

所有阶段退出码为 0，无超时。审计包括 private 和生成声明，只允许
`propext`、`Classical.choice`、`Quot.sound`；交付数学源码没有 `sorry`、`admit`、
自定义公理或 `native_decide`。固定 LSP 对修订后的新增区段报告零诊断。

使用现有固定 mathlib 缓存，没有从零重建依赖。机械验收确认当前陈述的证明与契约，
不能替代原文覆盖范围审查；二重核的缺口仍是独立审查中的未解决事项。
未提交、未推送。

## 实际项目路径复核

交付路径为 `/Users/zheli/科研/AI4MATH/Char2Theta`，数学源码与受审 v3 逐字节一致。
最初直接使用临时路径的 v3 基线检查实际项目，被 harness 的绝对路径绑定规则拒绝；
该尝试不计作验收通过。保留 v3 后，先核对全部契约文件一致，再新建绑定实际路径的 v4。
`root-transfer.json` 记录：v4 与 v3 的全部 baseline 字段相同，唯一变化是 `root`。
未修改验收程序、数学陈述、定义、证明或受保护文件。

实际 v4 全检结果为 **VERIFIED**，原始记录见 [INSTALLED_VALIDATION.json](INSTALLED_VALIDATION.json)。
运行标识：`20261021-174723-90aded71`。8 模块、22 目标及 1570 声明审计全部通过，
所有执行阶段退出码为 0，无超时。活动基线已指向实际路径的 v4。
持久外部状态位于 `/Users/zheli/科研/AI4MATH/review/char2theta_metaplectic_commutant_20261021/`。
