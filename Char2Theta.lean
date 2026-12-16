import Char2Theta.Section4.UnramifiedCliffordLabels
import Char2Theta.Section3.RamifiedConstituents
import Char2Theta.Section3.RamifiedInertiaTransport
import Char2Theta.Section4.QuadraticFieldImageTable

/-!
# Notation and conventions、格表示与 Heisenberg 商：总入口与阅读顺序

`import Char2Theta` 导入第一至四章当前的全部已形式化内容。入口导入 `Section3.RamifiedConstituents`、`Section3.RamifiedInertiaTransport`、`Section4.UnramifiedCliffordLabels` 和 `Section4.QuadraticFieldImageTable`，
其传递依赖包含有限群与局部分析两条分支；覆盖范围及路径迁移见 `README.md`。
每个主题文件开头均有中文内容总览。

* `FiniteBasics`：共用的中心扩张、有限坐标、复相位及特征延拓工具。
* `Clifford`：Pauli、Heisenberg、自同构与辛提升，直到 Clifford 正合列 (1.1)。
* `DyadicArithmetic`：整数环、DVR、剩余域、数值公式及商环比较。
* `DyadicCharacter`：局部拓扑、导子、有限核障碍及光滑特征存在性。
* `DyadicLatticeModel`：紧开格、局部／有限函数模型、delta 基和根算子。
* `DyadicFourier`：Fourier 积分、有限限制、自对偶归一化、反演和 Plancherel。
* `DyadicWeil`：完整 L² 酉算子、Gaussian 与 Weil 关系、光滑 Schrödinger 表示及协变。
* `DyadicPfister`：有限域二次型、各向异性整数格与 Pfister 指数的局部算术。
* `DyadicMetaplectic`：Gaussian 正规分解、实际群的唯一平方特征及精确二符号核。
* `DyadicTopology`：原导出群的拓扑、二重覆盖、紧开积分原像及 Weil／格表示与 `K`-type 接口。

实际投影的拓扑二重覆盖及 Schwartz–Bruhat Weil 表示的光滑性已经证明。
原文统一命名、同余原像及 `K`-type 接口已补齐。第二章按下列模块继续：
* `CanonicalRoots`：规范根提升、精确算子公式、有限参数下降及深单位环面作用。
* `LatticeRepresentation`：积分根生成原 `K̃`、局部整环消元及命题 2.1 的格表示不可约性。
* `LevelFour`：模四正规分裂、式 (2.6)、固定向量、不分裂性及非零复系数二上同调类。

第三章从 `Section3.Heisenberg` 开始：整数 Heisenberg 群、正规子群 `N_L`、
商群中心及其 μ₄ 特征，以及原格空间上的 Schrödinger 作用下降。
`Section3.CongruenceImage` 继续证明原模二同余像等于 `P_J`，并确定分歧奇偶对应的标量。`Section3.CongruenceOrder` 计算同一实际像的阶。`Section3.WeilCenter` 确定整个 Weil 像的中心。
`Section3.GroupOrders` 证明推论 3.4 的四个群阶及有限格表示核的同构与秩。
`Section3.Restriction` 证明定理 3.5 的无重数分解，并判定模二同余原像上格表示的不可约性。
`Section3.RamifiedEigenspaceLabels` 以中心位移的特征标记 §6.3 的原格子空间，陈述维数与内直和公式。
`Section3.RamifiedConstituents` 将这些子空间识别为模二限制的两两不等价不可约分量。
`Section3.RamifiedInertiaTransport` 给出 §6.3 的标签运输、惯性群判据及指数 (6.7)。
`Section3.Multiplicity` 构造非分歧重数空间的剩余域辛群作用与式 (3.8)，并证明射影下降障碍。

第四章的 `Section4.Q2Clifford` 处理 ℚ₂ 的实际 Weil 像、标准 Pauli 核与中心。`Section4.Q2Normalizer` 处理共轭作用、Clifford 群及其射影商。`Section4.Q2Weyl` 计算秩一 Weyl 根词的精确相位。`Section4.Q2Gates` 证明一般秩规范门的系数域，并比较改用实 Hadamard 所得的线性群。`Section4.Q2Kernel` 刻画模四表示核的投影像，并确定核的秩。`Section4.FiniteImages` 给出一、二比特数值表和忠实性判别，以及非分歧 Pauli 正合列与 Clifford 嵌入。
`Section4.UnramifiedSymplecticStrict` 给出专著 §7.2 的剩余域 Pauli 标签坐标，并证明相应辛群的严格包含。
`Section4.UnramifiedCliffordLabels` 陈述 Weil 矩阵的标签交换图及有限群、正规化群与射影商中的真包含。

`Section4.RamifiedQuadraticCoefficients` 构造分歧二次域的整数坐标、缩放迹和加法特征。
`Section4.RamifiedQuadraticOperators` 在分歧二次域的有序 delta 基中陈述秩一根与 Fourier 矩阵、Weyl 相位及 Weil 像的生成等式。

`Section4.QuadraticFieldImageTable` 陈述分歧同余像的三位坐标、第 23 页的三行群阶及两个二次域相应群的非同构。

`Audit.lean` 单独检查所有项目声明的公理依赖。
-/
