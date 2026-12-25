# 第三篇的文献对照与贡献边界

2026 年 12 月 25 日。主审 Astra 与 Sol 分别检索，按输入集合、极值顺序、参数趋近方式及误差范数逐项对照。另附 [Sol 的原始记录](literature-independent.md)。Sanders 定义的印刷页为 256，含封面 PDF 的第 3 页。下文页码以原文为准。

## 能够确认为同一对象的结果

[Sanders，Weighted Sidon sets，定义 1.0 和 §1.2](https://msp.org/pjm/1976/63-1/pjm-v63-n1-p21-p.pdf#page=3) 给出的加权 Sidon 范数，取群为圆，频集为所有整数，权重为 $w_\ell=(\ell-1/\varphi)^{-2}$，就是本文的 $\mathcal K$。三角多项式的测试球可以换成复 $L^\infty$ 单位球。对后者用 Fejér 平均，范数不增，任意有限组系数逐点收敛。先取有限组的极限，再扩大频集即可。该范数的定义及其 Parseval 上界已明确见于 [原文](https://doi.org/10.2140/pjm.1976.63.255)。

第 10 节的对偶表达式来自逐系数选相位和积分对偶，权重绝对可和。已知周期 Green 函数一个固定相位的核范数只代入一个测试序列。要得到这里的值，还要在所有复相位上取上确界。[Green 与 Ruzsa](https://doi.org/10.1017/S0305004104007911) 的 Hardy–Littlewood majorant 问题与规定系数模的问题有关。[Kislyakov](https://numdam.org/articles/10.5802/aif.1138/) 还讨论连续函数 Fourier 系数的支配与乘子估计。检索中未找到可以直接代入本权重、给出同一窄区间或精确值的定理。本文只证明变分式及有理包围，不声称给出了 $\mathcal K$ 的闭式、唯一极值相位或旧范数的新定义。

## 相近方法与仍需另证的命题

| 已有来源 | 本文用到的事实或相近问题 | 仍需专门证明的部分 |
|---|---|---|
| [Magaril-Il'yaev 与 Osipenko](https://www.mathnet.ru/eng/sm637) | 由给定的 Fourier 数据恢复函数及导数。不可区分输入是最坏误差下界的通用方法。 | 本文只知道外力的低频系数，要估计解的水平位移。观测力的相位变化与未观测部分共享一个范数预算。定理 1.2 要在半径不趋零时仍给出首项。 |
| [Berretti 与 Gentile，式 (2.15)](https://www.mat.uniroma3.it/users/gentile/ricerca/lavori/beg4.pdf#page=6) 和 [Chavaudret 与 Marmi，定理 1、2](https://arxiv.org/pdf/2106.13472#page=3) | 频率支撑的组合与最大公因数对缩放和解析线性化半径已有作用。前文的单个正标签 $j$ 进入 $q\mathbb Z$ 的最少次数为 $q/\gcd(q,j)$。 | 本文的同余为 $L+jm\equiv0\bmod P$，有未知载频带来的移位。固定实转数，在增长的频窗内对真解的一条余类求绝对质量。单观测波的算术公式来自第二篇。本篇判定何时很多观测波可以超过单波的阶。 |
| [Fox 与 Meiss](https://arxiv.org/abs/1304.7537) | 多谐波广义标准映射已有数值共轭与临界性研究。 | 本文在小球中取最坏恢复误差。定理 1.3 的两组尺度来自同一转数，最近部分商有增长的共同后缀。需要在相同的单波对照下证明两组幂次不同。 |
| [Lebedev，第 2 至 3 页](https://arxiv.org/pdf/1112.5677#page=2) 和 [Graham 与 Kolesnik](https://doi.org/10.1017/CBO9780511661976) | 固定光滑相位的全谱 Wiener 范数有平方根增长规律，差分和指数和估计也是已有方法。 | 第 3 至 8 节的相位随外力和尺度变化，等差数列的步长也变化。保留首常数还需要带符号的相关和、真解返回差的变差界、连续删区后的网格切分。仅用固定相位全谱估计会丢失一个幂。 |
| [Carminati、Marmi、Sauzin，§4](https://arxiv.org/pdf/1104.2979#page=23) 和 [Figueras、Haro、Luque](https://arxiv.org/abs/1703.06809) | 线性化方程的通量分解和小除数的有限项控制。 | 第 9 至 13 节用这一类工具把观测成本化为 $2\pi\|\psi\|_{A^{7.01}}/T$，给出过渡门槛、局部二次增长和相位的真实实现。尤其要允许 $k=Q$ 以及负的移位。 |

## 查新结论

主要检索组合包括 generalized standard map / multiharmonic / Lindstedt scaling / support gcd，fixed rotation / recovery / Fourier data，oscillatory phases / Wiener algebra / arithmetic progression，weighted Sidon constant / inverse square / majorant / Fourier multiplier。另用论文全文索引检索 response、regularity、sharp error，回到原文核对近邻。

在所核查的原文中，未辨认出与三条主定理量词和结论都相同的结果。尤其需区分三件事。其一是每个截止的阶，其二是固定转数在第二跳时带半径成本的首项，其三是另一转数内部的两组前史比较。单独出现加权范数或共振组合不等于已有这些恢复定理。此处的判断受检索语言、全文可用性、未收录稿件及不同学科记号限制，不能据以宣称优先权。
