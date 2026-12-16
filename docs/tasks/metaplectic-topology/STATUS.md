# 实际 metaplectic 拓扑与光滑 Weil 表示

范围：原文 §1.3 的正秩 metaplectic 投影以及第一章的光滑表示约定。

原实际导出群与原投影保持不变。新增 `derivedIntertwinerTopology` 为原投影与离散测试向量轨道共同诱导的拓扑，证明 Hausdorff 拓扑群、连续局部截面及开投影，复用 Mathlib 的商映射／离散核覆盖定理得到 `IsCoveringMap`。每个纤维的 `Nat.card` 为 2。

`derivedIntertwinerSchwartz_smooth` 与 `derivedIntertwinerSchwartz_genuine` 针对既有整个 Schwartz–Bruhat 测试函数空间及原作用。光滑性在上述明确指定的群拓扑下成立；本任务没有声称完整 L² 空间的所有向量光滑。

无新增数学假设。覆盖及 genuine 性使用原文 n≥1；其余基础条件沿用有限 dyadic 扩张与导子 (1.2)。没有更换群为投影像、抽象替代扩张或预先假定分裂的群。

证明路径：紧支撑的参数局部恒定性；逆函数定理给出 1 附近的平方；平方指数特征局部恒定；Bruhat 坐标连续；平方特征核等于原导出群；连续局部截面；开投影与离散核覆盖。

全套机械验收结果记录于 `VERIFICATION.json`，独立审查记录于 `REVIEW.md`。LSP 的原始诊断与探索快照保存在项目外的本次 review 目录；MCP 请求和诊断响应已归档。stdio 关闭时出现的上游 asyncio 清理警告及退出码 0 仅见会话工具输出，未另行归档原始 stderr 与退出状态。

本轮不宣称第一章或 §1.3 全部完成：原文统一接口、其余规范提升与 K-type 条件仍按 README 的范围待补。未提交、未推送。
