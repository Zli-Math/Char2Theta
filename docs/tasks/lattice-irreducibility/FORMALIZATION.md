# 形式化阶段与冻结基线

以下记录声明与任务范围的演进；各旧快照均保留，未静默覆盖。v6 完整验收通过后仅更新交付说明，数学源码除导读注释外不变。

v1: explicit type parameters required to elaborate the unchanged tauL irreducibility proposition.
v2 -> v3: include the already declared conductor condition hψ in the phase-separation theorem; it was omitted by Lean section variable inference because it does not occur syntactically in the conclusion. The source Proposition 2.1 uses (1.2), so this restores the source assumption, not a new mathematical assumption. Other target statements unchanged. Old snapshots preserved.
v3 -> v4: add unconditional existence of a negative Weil defect with both parameters integral units, for the kernel part of integral root generation. Previous seven proved declarations and assumptions unchanged.
v4 -> v5: add local-domain matrix elimination and symmetric-shear generation. They apply to the existing Integers F instance without new assumptions. Existing eight declarations unchanged.
v5 -> v6: add actual algebraic root subgroups, their integral projection, the Gaussian diagonal words and central sign, and generation of the original metaplecticK. Positive rank is explicitly n≥1 in §1.3 p.3 of the source PDF. No unramified or character restrictions added. Previous twelve declarations unchanged.
v6 -> delivery: after the 20-target full proof check, update only module introductions, README coverage, task description and task board, and add task documentation. All mathematical definitions, statements and proof bodies remain byte-identical. A separate delivery snapshot must verify the final project root; previous baselines remain unchanged.
