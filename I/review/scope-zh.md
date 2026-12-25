# 第一篇的补充查新与判断

2026-12-25。两次检索分别从扭转映射和逼近论出发。实际查过的英文检索词包括 invariant curves regular dependence、finite differentiability twist maps、Lindstedt series small divisors Wiener、sharp Taylor approximation、best polynomial approximation 和 perturbation modulus。另查法文 Herman 专著及 2025–2026 年相近预印本。本文引用的预印本按所查版本划定结论。书目见正文和 [独立复核](literature-independent.md)。

## 直接对照

| 问题 | 已有原文给出什么 | 本文需要另外证明什么 |
|---|---|---|
| 已知的扰动响应 | [Douady，第 7.2 节及 7.3 节注 4](https://doi.org/10.1017/S0143385700004697)研究固定转数下不变集位置的一阶近似，并讨论更高阶位置展开。 | 需给出有限正则外力到归一化水平位移的有界系数门槛、逐半径同阶上下界。 |
| 解析邻域里的同一方程 | [Helfter，Theorem F，式（20）](https://arxiv.org/pdf/2609.15617#page=28)对解析势证明全纯依赖。 | 在权重 Wiener 球上，有限截断的复参数盘会随频率收缩。需要统一追踪常数并处理整球极值。 |
| 一致收敛半径 | [Berretti 与 Gentile，式（2.18）及（2.19）](https://www.mat.uniroma3.it/users/gentile/ricerca/lavori/beg4.pdf#page=6)已对解析扰动类取下确界，研究复转数趋近有理点时的重标度收敛半径。[Gentile，定理 1.1 及 1.2](https://arxiv.org/pdf/1310.6881#page=2)含解析情形和级数抵消。 | 固定实转数，改变外力球大小，考察截断后余项。二者半径的定义和极值次序不同。 |
| 线性逆与小除数 | [Carminati、Marmi、Sauzin，第 4 节](https://arxiv.org/pdf/1104.2979#page=23)给通量分解。[Figueras、Haro、Luque，第 2 节](https://arxiv.org/pdf/1703.06809#page=3)讨论线性上同调估计的尖锐性。 | 两次求逆本身不构成新颖性。本文重点是带最大频率标签的系数尾归纳，以及物理波源在低输出行中的精确因子。 |
| 最佳逼近 | [Brudnyi 与 Kalton，第 1 节](https://arxiv.org/pdf/math/9910160#page=1)讨论有限维凸集上的差分模与最佳多项式误差。 | 这里对无限维实输入球到 Wiener 空间的特殊非线性映射构造逼近多项式，证明同一组实频率节点同时测试任意候选。 |

## 谱限制的另一类量词

[Tong 与 Li，预印本定理 1.1](https://arxiv.org/pdf/2612.21825#page=4)在维数至少为二的环面流问题中预选稀疏支撑和范数，再对每个 Diophantine 频率作带常向量校正的 $C^1$ 线性化。这说明特别的谱约束会改变持续性所需的光滑度。本篇允许球内的所有实零均值外力，包括为每个半径选定的混合频率。本文的必要性限于规定的输入球、输出范数与响应阶数，不外推至受限谱类。另见 [Alazard 与 Shao，定理 1.1](https://arxiv.org/pdf/2312.13971#page=3) 的拟微分约化及 Sobolev 正则性下的存在定理。它与固定转数下水平位移的逐半径误差问题有不同的目标量。

## 等价形式与边界

单独的算术量可以写成线性乘子的平移模，见英文第 6.5 节。对角算子的公式由取单个余弦立即得到。把方程改为线性方程后，线性平移模仍为正，最佳逼近与 Taylor 余项都为零。因而线性恒等式本身不能作为非线性下界的文献替代。

未在查到的定理中辨认出等价的固定阶系数尾、整球逐半径误差和全部固定次数的差异公式。检索有语言、收录及版本限制，没有据此主张首创或排除未收录的等价结果。Herman 的端点持续性、解析参数依赖、Levi–Moser 分解、同相树项和有限差分方法均有先例。
