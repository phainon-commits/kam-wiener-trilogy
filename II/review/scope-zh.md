# 第二篇 · 新颖性与等价表述核查

2026 年 12 月 25 日。主审和 Sol 分别从动力系统和最优恢复出发，另核对 Wiener 范数与算术级数。公开资料检索使用 optimal recovery from Fourier coefficients、radius of information for nonlinear solution operators、prescribed Fourier information、optimal reconstruction、KAM invariant circles Fourier residual、small divisors truncation、Beurling–Helson arithmetic progression 及相应变体。检索受限于公开原文、作者库、数据库收录和翻译差异。读不到全文的结果只用于定位，不据此断言没有类似定理。

## 逐命题比较

| 命题 | 最近的已有材料 | 正文中另行论证的内容 |
|---|---|---|
| 最坏误差与不可区分输入 | Traub、Wasilkowski、Woźniakowski 的 [Information-Based Complexity](https://www.cs.columbia.edu/~henryk/html/body_information_based_complexity.htm) 系统给出信息半径的框架。[Magaril-Il'yaev、Osipenko](https://www.mathnet.ru/eng/sm637) 研究从有误差的 Fourier 数据恢复函数与导数。 | 观测对象是外力，目标是非线性解映射。定理 1.1 的增量在于全局极值被同一背景上的一列控制，绝对误差达到 $O(t^2\rho_N)$。一般不可区分性论证直接给出半直径下界，不提供这个上界。 |
| 已有的参数依赖与 KAM 校验 | [Douady](https://doi.org/10.1017/S0143385700004697) 讨论扰动引起的位置改变。[Helfter 的定理 F](https://arxiv.org/pdf/2609.15617#page=28) 讨论解析势的全纯响应。[Figueras、Haro、Luque](https://arxiv.org/abs/1601.00084) 从近似环面及残差作严格验证。 | 即使每个有限外力都能精确求解，仍须对相同前缀对应的全部未知尾部比较。把解映射在零点一次线性化只给加性误差，不足以解决随 $N$ 缩小的误差尺度。 |
| 两次小除数与参数变化 | [Carminati、Marmi、Sauzin 的式（45）](https://arxiv.org/pdf/1104.2979#page=23) 和 [Su、de la Llave](https://arxiv.org/abs/1104.5274) 提供已有约化方法。 | 第 2 节中归一化的逆参数修正与第 7 节的有限算法供本文使用。级数展开是 Lagrange 反演的直接应用。正文不把 Lagrange 反演、均值校正或两次一阶求逆列为新的基本工具。 |
| 指数相位的绝对 Fourier 和 | [Lebedev，第 2 至 3 页](https://arxiv.org/pdf/1112.5677#page=2) 回顾光滑非恒定实相位全谱的平方根增长及其经典证明。 | 本文沿指定同余类取和，对变化的频率、模数和相位保持一致估计。通过交换输入输出指标、对隐藏载频作平均和控制平移后的逆差分乘积，得到定理 1.2、1.3 的投影和最大公因数。全谱平方根律单独不足以推出这些结论。 |
| 线性尾律的两类检验 | 线性乘子的尾部等于对角权重上确界。连分数最佳逼近与基本分离估计是标准事实。 | 类别判据、固定转数检验以及高型反例都要用到真实上下界。定理 6.2 的常数可依赖给定转数。该检验在较大指数下只保留必要方向。 |

## 可能的等价写法

- 可把 $J_N$ 写成信息纤维像集的最小覆盖球半径再取上确界。半直径和半径在一般范数空间只保证固定因子的关系。本文的相对误差趋零需要证明第 3 节的高频比较。
- 把每个实频率对视作加权二维欧氏球，剩余未知部分是这些块的 $\ell^1$ 和。在线性化后，算子范数等于最大列范数。这是一个直接的凸性事实。先线性化再取列还不能解释所有真解为什么可共用一个已观测基点。
- 投影到 $P$ 的倍数也可写成 $P$ 个等距平移的平均，或周期化后的 Wiener 范数。须保留带宽、真实外力约束和剩余预算。只计算模方平均会丢失绝对值和。
- 全局 $J_N$、每份数据的局部最优半径、可自由选择的最佳 $N$ 条测量，三者量词不同。本文不宣称后两项的尖锐值。

在核对到的原始结果中未发现同时覆盖这些量词、权重和联合参数的等价定理。现有证据足以界定稿件的拟议贡献，不能证明普遍优先权。另见 [Sol 的检索与有限检查记录](sol-checks.md) 及两份整稿复核。
