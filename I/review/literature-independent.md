# Paper I 独立近邻文献核查

2026-12-25 新加坡时间 16:30:14 开始。Astra / fixed_audit25 复核，主审 Astra 决策。16:30:19 先列 papers/I 及 review 再读 introduction.tex，核查底稿 SHA256 前缀 BC62EBB39C7A。仅用网页检索、公开 HTML 及远程原文阅读，未保存外部 PDF。本记录属于选择性对照，不是优先权鉴定。

## 判断

- **持续性和唯一性已有近乎直接的交集。** 对常型转数，$A^3$ 小强迫给出 $C^3$ 小的精确扭转映射扰动。Herman 已给此时的图持续性和唯一性。稿中需要强调水平角参数的控制、从强迫到位移的响应和算术定量。勿称首次达到常型三阶门槛，勿把本稿的存在性假设说成必要条件。
- **同一归一化方程对势的全纯依赖已有明确先例。** Helfter 的 Theorem F 直接涉及 $V'(\mathrm{id}+U)=\Delta U$ 和零均值。形式系数沿解析方向存在、归一化、二差分分解、二次收敛、低正则 KAM 分层均有文献背景。低正则 Wiener 输入球上，解析条带随频率收缩，须量化每一个壳的代价。固定解析邻域结果不能直接提供这些估计。
- **最稳妥的贡献描述是写出比较量和量词。** 第一项在 $n\ge2$ 判别全部有限阶有界性，分别比较输入和输出截断尾。第二项在每个小半径给真实误差 $t^n\sup H_{n,q}\min(1,tq)$，区分紧方向集和全单位球。第三项在稿列条件下允许所有连续次数 $\le m$ 的输入多项式随 $t$ 改变，得到 $t\sup K_q\min(1,(tq)^m)$。本次检查的定理中没有辨认出等价表述。这里 $n=1$ 的系数判别与截尾是对角乘子的直接计算，$m=n=1$ 两个误差标度相同。不可把这两点分别包装成一般性的突破。

## 原文定位和重合范围

### A. 正则门槛和变化量

1. M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau*, II, Astérisque 144 (1986)。[原书 V §7.10–7.11，印刷第 78 页](https://numdam.org/item/AST_1986__144__1_0.pdf#page=79)，[出版方目录与摘要](https://smf.emath.fr/publications/sur-les-courbes-invariantes-par-les-diffeomorphismes-de-lanneau-vol-ii)。已核对原书该页。§7.10 是局部精确典范嵌入的推论，小 $C^3$ 时存在唯一指定转数的本质不变曲线，另给图函数正则性；§7.11 讨论 $C^{2+\mathrm{Lip}}$。第 VI 章引言明确指向 [§4.4，印刷第 121–124 页附近](https://numdam.org/item/AST_1986__144__1_0.pdf#page=122) 的 Besov 平移曲线结果。已查该章引言和证明片段，扫描符号不够清楚，未将具体 Besov 指数与 $A^r$ 等同。图函数以物理角为自变量，本稿以刚性转动参数为自变量，二者的导数、规范和正则性不能直接互换。[Kong–Wang，§4.2 Lemma 4.1，p.22](https://arxiv.org/pdf/2611.16616#page=22) 也明确复述 V §7.10 的局部版本。
2. R. Douady, [*Regular dependence of invariant curves and Aubry–Mather sets of twist maps of an annulus*](https://doi.org/10.1017/S0143385700004697), ETDS 8 (1988), 555–584，[原文 Theorem 2 与 §7.3，pp.566–567](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/19218E4F3846E0AFF609F138973E51DD/S0143385700004697a.pdf/div-class-title-regular-dependence-of-invariant-curves-and-aubry-mather-sets-of-twist-maps-of-an-annulus-div.pdf#page=12)。已读定理与 §7.3 Remarks 1, 2, 4, 6。固定 Diophantine 转数下对不变集位置有连续线性近似和高于一次的误差控制；第 4 条指出在更高正则性和更多正规形下可扩展至任意固定阶，第 6 条说明给出的正则参数并非最优。勿称首次考察映射扰动的可微响应，也不要把该备注写成已给任意阶尖锐 Wiener 双侧定理。本文不引用扫描不清的具体范数指数。
3. Y. Liu and L. Wang, [*Moser's twist theorem revisited*, DCDS 51 (2026), 514–541，正文 §1 式 (2) 与 Theorem 1.1](https://www.aimsciences.org/article/doi/10.3934/dcds.2026038?viewType=HTML)，[预印本 Theorem 1，p.2](https://arxiv.org/pdf/2502.10969#page=2)。出版页摘要以常型和 $C^{3+\varepsilon}$ 持续性概述，正文定理明确处理由收敛分母 $q_n$ 和缩放势 $q_n^{-4-\varepsilon}V(q_n x')$ 产生的族，讨论图函数正则性。不能将该定理按摘要扩写成所有低正则强迫的全球结论。高频单项试验和常型持续性本身都有先例。
4. Q. Li, Y. Liu and L. Wang, [*Persistence of invariant graphs for twist maps under analytic perturbations*, §1.2 Theorem 1，p.4](https://arxiv.org/pdf/2608.05239#page=4)。给任意发散整数频率序列和特殊衰减振幅的图持续性及 Gevrey 范数分离。另见 Liu–Wang [*Herman's converse KAM mechanism revisited*, Theorems 1–2，pp.4–5](https://arxiv.org/pdf/2512.03313#page=4) 的特定破坏构造。二者均须区分特定族与完整 Wiener 球，以及破坏/持续问题与已有解的最坏逼近误差。
5. J. Pöschel, [*KAM below* $C^n$，p.2，Differentiable KAM Theorem](https://arxiv.org/pdf/2104.01866#page=2)，Z. Tong and Y. Li, [*Sharp regularity of a weighted Sobolev space ...*, Theorem 1.6，p.8](https://arxiv.org/pdf/2604.04665#page=8)。已读两者的定理陈述。前者在转动向量场带修正参数的 KAM 问题采用分块 Fourier 范数，后者解释其加权 Sobolev 正则性和 Dini 型条件。只宜作临界光滑度与分块控制的背景，维数、修正项、方程和空间都需区分。

### B. 同方程、逆算子、正规化和级数

6. M. Helfter, [arXiv:2609.15617v1，2026-09-14](https://arxiv.org/abs/2609.15617v1)，[§3.1 Theorem F，式 (20)，p.28](https://arxiv.org/pdf/2609.15617#page=28)，[紧接着的式 (21)，p.29](https://arxiv.org/pdf/2609.15617#page=29)。已读原定理。解析势零点的邻域内有 tame holomorphic 的归一化水平位移映射，容许复转数并在实 Diophantine 转数上给出解析共轭。式 (20) 对应本稿 $F=V'$，不是只讲 Mather 函数的摘要近邻。式 (21) 的修正 Newton 明确采用加法更新和 Levi–Moser 交换子。这里的解析势邻域不能在不估常数的情况下换成整个有限正则输入球。不能宣称首次对全势、解析方向、固定转数证明连续或全纯响应。
7. [Levi–Moser 原论文 DOI](https://doi.org/10.1090/pspum/069/1858552) 只核对书目信息，方法根据实际阅读的 Carminati–Marmi–Sauzin [*There is only one KAM curve*, §4，式 (42)、(44)、(45)，Lemmas 14–16，预印本 pp.23 ff.](https://arxiv.org/pdf/1104.2979#page=23) 和上条式 (21) 判断。前者明确把修正线性化归于 Levi–Moser，且式 (45) 给 $A\Delta v-v\Delta A=\nabla^-(AA_+\nabla^+(v/A))$。故通量分解、兼容条件和两次一阶求逆不是可主张的新方法。本稿可具体说明采用 $h\circ(\mathrm{id}-w)^{-1}$ 再作参数平移，直接消除新旧力之差，追踪不含 $F''$ 的单步常数。这与所核两处的加法更新有可见区别，不能据此断言逆坐标思想首创。
8. X. Su and R. de la Llave, [arXiv:1104.5274，§4 的算法与 §4.3，pp.13–17](https://arxiv.org/pdf/1104.5274#page=13)，[§6.1.1–6.1.2，pp.27 ff.](https://arxiv.org/pdf/1104.5274#page=27)。一维准周期介质的平衡方程有相近差分结构，Algorithm 14 和估计涉及修正 Newton，§6.1 讨论微扰级数各阶及收敛。勿把通用后验思想或由归一化递推取系数称为本稿独有。
9. G. Gentile, [arXiv:1310.6881，Theorem 1.1](https://arxiv.org/pdf/1310.6881#page=2)，[Lemma 3.16，p.13](https://arxiv.org/pdf/1310.6881#page=13)。解析精确辛扭转问题已有 Bryuno 条件下的存在性和自能抵消。F. Bonetto, G. Gallavotti, G. Gentile and V. Mastropietro, [*Lindstedt series, ultraviolet divergences and Moser's theorem*, Theorems 1.4–1.5，预印本 p.2](https://arxiv.org/pdf/chao-dyn/9511009#page=2) 研究特殊非解析偶势哈密顿系统对标量参数的解析性与求和抵消。后一来源扫描符号较差，使用范围限于题材、定理对象和定理位置。不能称首次研究非解析扰动的级数抵消。

### C. 逐半径逼近

10. Y. Brudnyi and N. J. Kalton, [*Polynomial approximation on convex subsets of* $\mathbb R^n$，§1 Basic definitions，p.1](https://arxiv.org/pdf/math/9910160#page=1)。已读有限维凸集上标量函数最佳多项式误差、差分模和 Whitney 常数的定义及文章范围。两点要分清：差分消掉低次多项式的下界方法是标准技巧；有限维 Whitney 常数依赖维数或几何，不能据此无说明地推出无限维 Wiener 球到 Wiener 空间的同阶上界。本文特定的上界需要真正估计截断后的 Taylor 试验多项式。

逐半径与最佳多项式还有一个内部判断。令 $m=n$ 且两个定理均适用，则在 $q\le1/t$ 上两个量的每个候选值完全相同，高频上 Taylor 比最佳的候选值多因子 $(tq)^{n-1}$。能否改变总体幂次要比较两个上确界，单个高频上的差异本身不足以证明。误差比较均只到常数因子，不给精确最佳误差、精确最优多项式或任意次数的统一定理。

## 可直接采用的英文措辞

Herman's invariant-curve theorem already gives persistence and uniqueness at constant type for small exact twist perturbations of class $C^3$. Douady studied the dependence of invariant sets on the twist map and discussed higher-order expansions under stronger smoothness assumptions. In the analytic setting, Helfter's Theorem F gives holomorphic dependence of the normalized horizontal displacement on the potential for the same equation with $F=V'$. We use the Levi–Moser factorization in the form of Carminati, Marmi and Sauzin, Lemmas 14–16. Our update composes the lift with an inverse change of parameter, so that the defect estimate does not require a bound on the second derivative of the kick. We study the response on finite-regularity Wiener balls and give two-sided estimates at each small radius, both for the Taylor polynomial and for approximation by continuous polynomials whose coefficients may vary with the radius.

建议作者将上段配上对应引用。标题中的 optimal regularity 最好明确限定为 *sharp regularity criteria for fixed-order response*。不宜声称最低存在正则性、任意转数无条件存在、整个输入球上的全纯性、任意阶无限展开收敛、不同坐标观测的同等结论，或对所有 Banach 空间的维数无关 Whitney 定理。

## 检索边界

主要组合包含 finite differentiability / twist maps / prescribed constant type / Besov / Wiener algebra / Lindstedt series / inverse reparameterization / best polynomial approximation / Whitney / Taylor remainder，另用指定 DOI、预印本号、作者及引文链定位。2025–26 近邻中多项是预印本。本次使用公开网站检索、原文定位及文献搜索，未穷尽付费数据库、其他语言、所有版本、未公开工作和后来更改。遇到部分 HTML、Numdam 地址或批次读取失败后，以对应远程原文、出版页或重新请求复核。Levi–Moser 原文未通读，未核定其全部更新变体。未核阅各文完整证明，亦未验证新稿数学正确性或编译。仅凭本次筛选不能排除另有同义定理、可直接推出本稿结论的强结果或独立并行研究。

检索和记录结束于 2026-12-25T16:36:10.6154667+08:00
