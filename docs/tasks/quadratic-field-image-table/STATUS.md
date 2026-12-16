# §7.2 二次域的同余像与秩一群阶表

2026-12-12，Round 5 的九个定理通过完整验收（`VERIFIED`）。独立审查结论为 **PASS**，发现数为 0。[完整验收回执](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170641-95bc1ca4/result.json) · [独立审查](REVIEW.md)

在 $F=ℚ₂(√2)$、$n=1$ 时，同余标签理想 $J=εR$ 有两个元素。原格上的 $-I,X_ε,Z_ε$ 两两交换、平方为一，三位指数给出每个同余算子的唯一表示，故 $P_J\simeq(C_2)^3$。两个二次域的格空间维数均为 4，模四覆盖、实际 Weil 像和像中心的阶逐列不同，对应的三对群分别非同构。[专著第 23 页](../../Char2Theta_monograph_68p.pdf#page=23) · [正式源码](../../../Char2Theta/Section4/QuadraticFieldImageTable.lean)

| 域（秩一） | 格空间复维数 | 模四覆盖阶 | 实际 Weil 像阶 | 像中心阶 |
|---|---:|---:|---:|---:|
| ℚ₂ | 2 | 96 | 96 | 4 |
| 非分歧二次扩张 | 4 | 7680 | 3840 | 4 |
| ℚ₂(√2) | 4 | 6144 | 384 | 2 |

## 冻结基线的顺序检查点

下表十次 `bash scripts/check.sh --stage progress` 均返回 `STAGE_PASSED`。0/9 至 8/9 的状态为 `IN_PROGRESS`，9/9 为 `PROOFS_CHECKED`，且 `next = null`。

| 完成数 | 本次证明 | 进度与源码 |
|---|---|---|
| 0/9 | 冻结九个定理头 | [进度记录](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-165512-5d66e23a/progress.json) · [当次源码](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-165512-5d66e23a/source/Char2Theta/Section4/QuadraticFieldImageTable.lean) |
| 1/9 | `epsilon_layer` | [进度记录](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-165708-fe1e64cd/progress.json) · [当次源码](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-165708-fe1e64cd/source/Char2Theta/Section4/QuadraticFieldImageTable.lean) |
| 2/9 | `levelTwo_generators` | [进度记录](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-165802-84fb2b4b/progress.json) · [当次源码](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-165802-84fb2b4b/source/Char2Theta/Section4/QuadraticFieldImageTable.lean) |
| 3/9 | `generator_relations` | [进度记录](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170010-5d745e57/progress.json) · [当次源码](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170010-5d745e57/source/Char2Theta/Section4/QuadraticFieldImageTable.lean) |
| 4/9 | `levelTwo_coordinates` | [进度记录](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170256-0e007988/progress.json) · [当次源码](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170256-0e007988/source/Char2Theta/Section4/QuadraticFieldImageTable.lean) |
| 5/9 | `rankOne_row_formula` | [进度记录](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170328-5a48f498/progress.json) · [当次源码](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170328-5a48f498/source/Char2Theta/Section4/QuadraticFieldImageTable.lean) |
| 6/9 | `q2_row` | [进度记录](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170359-20e735a0/progress.json) · [当次源码](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170359-20e735a0/source/Char2Theta/Section4/QuadraticFieldImageTable.lean) |
| 7/9 | `unramified_row` | [进度记录](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170527-f337f60e/progress.json) · [当次源码](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170527-f337f60e/source/Char2Theta/Section4/QuadraticFieldImageTable.lean) |
| 8/9 | `ramified_row` | [进度记录](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170555-adb9e61b/progress.json) · [当次源码](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170555-adb9e61b/source/Char2Theta/Section4/QuadraticFieldImageTable.lean) |
| 9/9 | `quadratic_nonisomorphisms` | [进度记录](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170620-c334d9ed/progress.json) · [当次源码](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170620-c334d9ed/source/Char2Theta/Section4/QuadraticFieldImageTable.lean) |

## 完整验收与独立审查

| 验收项 | 结果 |
|---|---|
| 完整 harness | 运行 `20261212-170641-95bc1ca4` 返回 `VERIFIED`，九个子进程退出码均为 0。[result.json](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170641-95bc1ca4/result.json) · [最终进度](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170641-95bc1ca4/progress.json) |
| 原文契约 | `SourceContracts.lean` 在 `-DwarningAsError=true` 下通过 120/120 条契约。前 45,730 字节与 Round 4 v2 冻结文件逐字节相同，保留原有 110 条，本轮追加 10 条。[Round 4 冻结契约](../../../../review/char2theta_ramified_quadratic_operators_v2_20261212/prove/source/harness/SourceContracts.lean) · [Round 5 冻结契约](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/source/harness/SourceContracts.lean) · [契约重放日志](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170641-95bc1ca4/07-source-semantics.log) |
| 传递公理审计 | 通过全部 3,381 个项目声明的审计，涵盖私有与自动生成的声明。允许的公理为 `{propext, Classical.choice, Quot.sound}`。[审计日志](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170641-95bc1ca4/08-audit.log) |
| 独立审查 | 隔离会话 `01a26a73-2244-7430-81a0-e1d1d5c7ffe3` 的裁决为 **PASS**。阻断、高、中、低四级发现数均为 0。[REVIEW.md](REVIEW.md) |
| 模块 SHA-256 | `44b28172e007ddd0678cdd5c60873d7fb4e0d748b9d6c37deb85a767eaf1905a`。[验收时的源码](../../../../review/char2theta_quadratic_field_image_table_20261212/prove/runs/20261212-170641-95bc1ca4/source/Char2Theta/Section4/QuadraticFieldImageTable.lean) |
