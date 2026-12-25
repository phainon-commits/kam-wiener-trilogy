# Paper II 独立核查，统一最坏误差与有限算术

复核者 Astra / fixed_audit25，主审 Astra 决策。新加坡时间 2026-12-25 16:50:20 开始，16:50:28 从 E:\Codex\2026-12-12\kam-wiener 清点。已读 work/joint-fourier-recovery/paired-mode-followup/full 内 uniform.tex、finite.tex、project.tex、noncompact.tex，另核对 compression.tex 中初值变化的相关片段及 papers/I 的真实入口。原 uniform、finite 的 SHA256 前缀为 9B90180C1F38、C5194CA6BABD，第一篇 iteration、coefficients、localization 前缀分别为 CCE035DF8A13、989A8FD303F0、201719EFB25E。本次未见第二篇合稿，审查范围为历史源及委托中的新构造，未修改正文或原件。

**判断**　支持统一 $t\Lambda_N^s(t)\pm C t^2\rho$，含 $s=0$、$A=2\tau$、$N=0$ 和限制已知背景支持的版本。有限算法建议用主审新方案，逐壳传递真实缺陷，避免虚力。复参数均值恰为零的说法正确，必须在每步对算出的有限 $w$ 重新施加加权规范。旧有限算法亦可保留，但依赖较多。$A>2\tau$ 时无需尾标量，$A=2\tau$ 时若不给额外信息，通用终止算法有实质障碍。下文给出完整证明衔接和误差余量。

## 一、引用边界与记号

第一篇 response.tex 中 context 为子节，系数、迭代和局部化分别是 §§2、3、4。为避免跨文件裸标签，建议在第二篇重列四行 Jacobi 公式和半页下述预备结论，术语引用用论文编号、题名或小节名。

- coefficients.tex 的 eq:jacobi、eq:inverse 给 $J_h=\Delta-F'(h)$，$a=h'h'_+$，$z=I_-(h'g)$，$c=-\langle a^{-1}z\rangle/\langle a^{-1}\rangle$，$w_0=I_+(a^{-1}(z+c))$，$\mathcal J_hg=h'(w_0-\langle h'w_0\rangle)$。恒等式是 $h'J_h\mathcal J_hg=\mathcal P(h'g)$。第一篇的 $\mathcal J_h$ 参数为**已复合的源**；第二篇宜写 $\mathcal C_h H=\mathcal J_h(H\circ h)$ 表示物理方向，不能漏复合或重复复合。
- iteration.tex 的 Lemma 3.1、Lemma 3.2、式 sumdef、sumcoarse 和 Proposition 3.3 给前缀解析条带、实小斜率、逆参数单步及收敛。其条带宽度 $2\beta_0/L\to\beta_0/L$ 可用任意固定较小常数和较小相对损失重复证明，只需调整小阈值。任意有限前缀到 $L$，补零到上一二进端点 $S<2L$ 即有宽度 $c/L$、斜率偏差 $\le Ct$。实解在 $A^{r-2\tau}$ 中收敛。非二进端点可以直接把前缀当作完整输入，或用部分壳的同一质量估计。
- localization.tex 末段给有限全纯族上的求导。若在任意实有限背景 $F$ 上改变次数至多 $L$ 的方向 $\Gamma$，先从真升映射起步，在更窄公共条带上做有限参数复 Newton。初始缺陷是 $-\lambda\Gamma(h)$，取足够小复邻域使 $L^{2\tau+1}|\lambda\Gamma(h)|$ 小。实交集用接触唯一性，故导数等于 $\mathcal C_h\Gamma$。这足以沿实段积分，无须无限维可微性，亦不要求复邻域半径对 $L$ 一致。零均值物理方向的兼容性用周期原函数。
- 不要带入旧 eq:paper-Jacobi、sec:compression、eq:compression-first、eq:compression-transfer，或 project 中涉及 gcd/metric 的孤立引用。指定前缀下的端点判别直接由本文下方第六部分证明。project 中的投影相位与背景压缩需要独立的算术层，该层不用于这里的有限网格或稀疏背景枚举。第一篇的逐半径逼近误差只提供背景，不能代替本文的列比较。

## 二、统一误差的尺度

取 $k=N+1\ge1$，$P\le8k<Q$ 连续收敛分母，重复初始 1 取后者。$A=r-s\ge 2\tau\ge2$、$r\ge2\tau+1$。$\rho=\sup_{i\ge k}i^{-A}d_i^{-2}>0$。对正负整数分别按与 0 的距离排序，各半圆点间距用正下标差控制。$B$ 前缀的逆平方和至多常数倍 $\min(B^{2\tau},Q^2+\rho B^A)$；单项平方最大界通过排序转化为和界，无额外行数。保留直至 $L$ 的整个首块，再用指数损失求和外二进环，得到尺度 $1/L$ 上一阶逆的代价 $C I_L$，其中 $I_L^2=\min(L^{2\tau},Q^2+\rho L^A)$。它同时给 strip sup 到 Wiener 和 Wiener 到 Wiener 两类估计。

以 $Q$ 和 $nP$、$n=\lceil k/P\rceil$ 为试验，$nP\le9k$，故 $\rho\gtrsim\max(Q^{2-A},P^2Q^2 k^{-A-2})$。即使 $P\ge k$ 亦成立。令 $X=\max(k,(Q^2/\rho)^{1/A})$、$\epsilon_0=Q^2k^{-r}+\rho k^{-s}$。则 $X\lesssim Q$ 且 $X\lesssim k(k/P)^{2/A}$，后者在 $P>k$ 只改变固定常数。$X Q^2k^{-r}\lesssim k^{1+2\tau-r}(P/k)^{2\tau-2/A}$，$X\rho k^{-s}\lesssim k^{1+2\tau-r}$。最后
\[
 Q^2 k^{1-A}\epsilon_0/\rho
 \lesssim (Q/P)^2 k^{3-r}+Q^2 k^{1-r}\lesssim1 .
\]
最后一步用 $Q/P\lesssim P^{\tau-1}$，不能只用 $Q\lesssim k^\tau$ 代替比值界。所有幂允许等号。

在共同条带上设两前缀位移差为 $\epsilon$，实插值控制复合指数的虚部，缩条带后斜率、倒数、中间标量差均至多 $C L\epsilon$ 乘各自的原有尺度。于是列差 $\lesssim L^{1-A}I_L^2\epsilon$。从已知 $G$ 开始沿升序每对的实线段加入未知力，当前前缀到 $G$ 的差由逐对积分给
\[
 \sum_{k\le S\le L}m_S I_S^2 S^{-r}
 \le C(t-\|G\|_r)\epsilon_0
\]
在 $c/L$ 条带上一致。$m_S$ 是实际增加的实对质量，部分段取已走长度。无需先用不相关的压缩结果或把 $s=0$ 的 $\rho$ 逐壳无权相加。对 $L\le C_2 X$，乘 $L^{1-A}I_L^2$ 再用前述两式给 $O(t\rho)$。

下界只走一对 $bH_{L,\theta}$，差为 $O(|b|I_L^2 L^{-r})$，列变动 $O(|b|I_L^4 L^{1-r-A})$。若 $\rho L^A\ge Q^2$，一因子用 $L^{2\tau}$，另一用 $2\rho L^A$；否则用 $4Q^4 k^{1-r-A}\lesssim\rho$。故任意 $L$ 均有同纤维相反端点半距离 $\ge b_*\|\mathcal C_{h(G)}H_{L,\theta}\|_s-C b_*^2\rho$，其中 $b_*=t-\|G\|_r$。这不需要列最大值达到，也不把上确界与积分交换。

## 三、高载波和单侧主行

在 $L>C_2 X$，$I_L^2\lesssim\rho L^A$。把源斜率、中间乘子和外乘斜率换为 1 的总代价 $O(t\rho)$，两处标量分别利用 $\langle z\rangle=\langle w_0\rangle=0$。$f=e(Lh)$ 满足 $(i-L)\widehat f(i)=L\widehat{(h'-1)f}(i)$，右端 $\lesssim tL e^{-c|i|/L}$。对角谱在正带外总开销为 $O(t\rho)$，负指数同理。丢弃两侧各自的带外项以后才对不相交的正负带取范数。共轭对半重相加恰为 1，故对每个相位的范数与正文 $V_L$ 之差都是 $O(t\rho)$，不是只对某个最优相位。

若 $V_L>\rho$，远于 $C_0 tL$ 的正带至多 $C\rho/C_0$，其余行若全低于 $c_3\rho$ 的权，则由平方和与 $\|f\|_2=1$ 得 $C\sqrt{c_3}\rho$，矛盾。即使 $C_0tL<1$，中心行仍在。选择 $i_0$ 后对 $U\le u\le c_4L$，$U=\max(X,2 C_0tL)$，$0<|i-i_0|\le2u$，$d_{i_0}\lesssim(\rho L^A)^{-1/2}$，$d_{i-i_0}\gtrsim(\rho u^A)^{-1/2}$。依次选大 $C_0$、小 $c_3,c_4$、大 $C_2$、小 $t_0$，使 $d_{i_0}\le d_{i-i_0}/2$ 且 $U<c_4L$。较大 $u$ 用整带和。由此除主行逆平方和 $\lesssim\rho u^A$。外环单圈开销 $\lesssim t\rho (u/L)^{A-1}$，因 $A>1$ 总和不含对数，且一经选行同样适用于 $h(G)$。

设 $q=(X/L)^A$，$p=|\widehat f(i_0)|$。主行 $i_0\ge k$，故权 $\le\rho(i_0/L)^r\le\rho(1+Ct)$。其余内行权和 $\lesssim\rho(q+t^A)$。因而 $1<V_L/\rho\le p+Cq\sqrt{1-p^2}+Ct$，给 $1-p\lesssim q^2+t$。当 $q\le\sqrt t$，直接用 $p+Cq\sqrt{1-p^2}\le\sqrt{1+C^2q^2}$，完全不需要比较位移。

若 $q>\sqrt t$，令 $f_0=e(Lh(G))$、$\Delta_0=\|f-f_0\|_2$，则 $\Delta_0\lesssim tL\epsilon_0\lesssim t q^{-1/A}$。因此 $q\Delta_0\lesssim t$，$\Delta_0^2\lesssim t^{2-1/A}\le t$。选 $v$ 为主行相位对齐的单位特征，注意这里对齐的是当前 $f$，不是 $f_0$。有
\[
 p-|\widehat f_0(i_0)|
 \le\Re\langle f-f_0,v\rangle
 =\Delta_0^2/2+\Re\langle f-f_0,v-f\rangle
 \le\Delta_0^2/2+C\Delta_0(q+\sqrt t)=O(t).
\]
第一步必须保持单侧。其余内行变化 $\lesssim\rho(q+t^A)\Delta_0$。故各隐藏段的导数范数至多 $\max(\rho,\|\mathcal C_{h(G)}H_{L,\theta}\|_s)+Ct\rho$。段长之和至多 $b_*$，同一背景下积分给上界。无限尾用第一篇在 $A^{r-2\tau}$ 的实际前缀收敛；因 $s\le r-2\tau$，没有端点损失。若只要求已知背景至多 $m$ 对，整个证明不改变。高载波截断 $L>C_1Xt^{-1/(2A)}$ 由小 $q$ 情形给出，必须额外保留 $\rho$。

## 四、新有限算法，建议替代虚力段

记 $W=\lceil Q/t\rceil+2$，$K=W^6$，$J$ 为满足 $2^J\ge W$ 的最小整数。每个非空二进壳 $S\le2N$ 作 $J$ 步。在本节 $\sigma$ 为一步允许损失，$c$ 为充分小固定常数。第一壳从恒等升映射开始。任意壳输入宽度 $2c/S$，各步损失 $\sigma_j=c 2^{-j-1}/S$，$0\le j<J$，所以 $\sigma_j\gtrsim W^{-2}$，结束宽度至少 $c/S$。保留余量供最终识别。$N=0$ 或所有壳为空直接用恒等升映射。

### 4.1 复均值恒等式

对实或复解析升映射 $h=x+u$，取 $w$ 足够小使 $|z|\le2$ 上 $\phi_z=(\mathrm{id}-zw)^{-1}$ 可由窄条带收缩得到，并有稍大的参数余量。第一篇单步中缩小缺陷阈值即可。设 $D_z=h\circ\phi_z-h$。固定 $x$ 对 $z$ 求导、再取第 $k$ 个 Fourier 系数，用 $y=\phi_z(x)$ 得
\[
 \partial_z\widehat D_z(k)
 =\int_0^1 h'(y) w(y) e^{-2\pi i k y}
                       \exp(2\pi i k z w(y))\,dy.
\]
分母 $1-zw'(y)$ 被 $dx$ 消去。变换后的积分路径从 $\phi_z(0)$ 到 $\phi_z(0)+1$，条带内解析周期被积函数允许移回实线，竖边抵消。因疏密条带中指数有余量，不用在一条线上交换无控制的 Fourier 双和；先对每个 $k$ 求系数，再由解析 Wiener 值的 Cauchy 展开识别。得到
\[
 D_z=\sum_{j\ge1}\frac{z^j}{j!}\partial_x^{j-1}(h'w^j),
 \qquad \langle D_z\rangle=z\langle h'w\rangle .
\]
若 $w$ 用加权规范，原始更新本来就已归一化；这加强了第一篇中允许平移的粗界，亦适用于复参数。有限算法必须先截 $w_0$ 再设 $w=w_0-\langle h'w_0\rangle$，乘积保留足够行以计算精确均值。只对 $w$ 作无权去均值或在规范后再删 $w$ 的行，结论未必成立。有限 $J$ 步中每步保留 $j=1,\ldots,W$，最后作 $\Pi_K$，所有位移均值仍严格为零。

### 4.2 一步精度及有限操作

把当前实多项式升映射 $h$ 当作精确输入，缺陷用当前真实前缀 $F$ 定义，算法代数运算只近似它。$F$ 是次数至多 $S$ 的三角多项式。以下估计针对这次输入和真实缺陷，而非与理想迭代的累积差。

1. 计算 $E=\Delta u-F(h)$，复合指数截到 $K$ 阶，倒乘子 $C_h=(h'h'_+)^{-1}$ 和其均值的倒数使用几何级数到 $K$ 阶。所有 $I_\pm$ 删除零行。用 $-h'E$ 为第一逆的输入，按原两逆和常数公式求 $w_0$，在完成后作带限，再施加加权规范。在普通卷积中不按 $K$ 循环折叠。当前 $h$ 已经是 $K$ 带限，故若 $\Pi_K$ 只留到 $w_0$ 一步，未保留的高行也不会影响最终均值。
2. 在当前条带内 $\|2\pi n u\|\le CW$，指数 Taylor 尾 $\sum_{j>K}(CW)^j/j!$ 比 $e^{-c'W^4}$ 小。倒数几何级数的偏离一的范数至多 $1/2$，第二倒数也有余量。有限个后续运算在各占 $\sigma$ 固定小份的条带上成本 $W^C$。特别是 $F(h)$ 本身用实小斜率和条带上的虚部给 $O(1)$ 级上界，不能将 $e^{CW}$ 当作后续不断累乘的放大率。空间投影的误差为 $\le W^C e^{-c'K\sigma}$，因 $K\sigma\gtrsim W^4$，缩小常数即得 $\|\widetilde w-w\|\lesssim e^{-c'W^4}$，导数也可得到同阶。可把这一步的总损失限制在 $\sigma/3$ 内，调整各固定比例与小阈值。
3. 对实际 $\widetilde w$ 和精确 $w$，在 $|z|\le2$ 的收缩映射统一成立，且对应逆的位移差至多 $C\|\widetilde w-w\|$。复合 $h$ 保持此界。按上式有限和截断，用半径 2 的 Cauchy 界在 $z=1$ 得 Wiener 尾 $O(2^{-W})$，无需单独估计 $W$ 次高阶导数。再投影到 $K$，可比较于完整更新的尾并保留条带损失。微分费用 $O(\sigma^{-1})$。总位移误差和斜率误差在本步末至多 $e^{-c_5W}$。为留足宽度，可把第一篇精确步的全部估计先作在总损失 $3\sigma/4$ 上，将剩余 $\sigma/4$ 供截尾、微分与缺陷比较。
4. 真缺陷在一次有限更新后的差异亦至多 $e^{-c_6 W}$。因为实更新之间的线段保持小斜率，$\Delta$ 有界且 $F'$ 在对应宽度 $O(1/S)$ 的像上至多 $C\sum |n|\,|\widehat F(n)|\lesssim t$。由此得到加性有扰动的真实缺陷递推，而不需算法实际测量条带范数。
5. $K$ 次指数和倒数仅在常数层嵌套，最宽的中间多项式次数是 $W^{O(1)}$。Lagrange 和的单项用普通幂、阶乘与频率乘子 $(2\pi i k)^{j-1}$，次数至多 $(W+1)K$（若 $w$ 已截断）。每步重新投影，故候选计算成本为 $W^{O(1)}$。$J$ 由整数倍增得到，未引入计算模型外的对数、求逆函数、一般指数或非整数实数的可变幂。内部数值可能很大，费用只按精确实运算计。

### 4.3 余误传递

令 $p=2\tau+1$，$X_j=S^p e_j$，$Y_j=C_0 2^{p(j+1)}X_j$，$C_0$ 取第一篇单步中吸收固定损失的常数。因 $S\le W$、$2^J<2W$，多项式因子并入指数余量后
\[
 Y_{j+1}\le Y_j^2+\delta,\qquad \delta=e^{-c_7W}.
\]
取 $Y_0\le1/4$ 且保证单步阈值。则 $Y_j\le Y_0^{2^j}+2\delta$。第一步直接成立，后续用 $Y_0^{2^j}\le1/16$ 即可。故 $Y_J\lesssim e^{-c_8 W}$，一壳斜率增长由 $\sum_j C Y_j+O(J e^{-c_5W})\lesssim Y_0+J O(e^{-c_9 W})$ 控制。下一非空壳的真初始缺陷为上一残差减去新增力在当前升映射上的复合，故 $Y_0\lesssim m_S S^{p-r}+O(e^{-c_{10}W})$。这一步只传条带上的残差，条带嵌套，且 $O(\log W)$ 壳内总斜率增量 $\lesssim t+O(e^{-c_{11}W})$。常数可统一选取：前壳终值由 $Y_0\le1/4$ 的固定上界控制，不要每过一壳把指数常数再减半。因 $t\gtrsim W^{-1}$，缩小允许半径即可同时保证余量和小斜率。

最后非空壳的输出在宽度 $c/S$ 至少保有指数小的真实残差。用第一篇完整 Newton 证明在损失 $c/(2S)$ 后存在指数接近的精确升映射，实际算法不必运行这一步。它归一化、实、递增，故接触唯一性识别为 $h(G)$。任意隐藏 $L\ge k$ 均有 $S<2L$，可取共同宽度 $c/(4L)$；新旧升映射的列差由条带 Lipschitz 界付 $W^C e^{-c_{12}W}$。该估计只用实小斜率，不要求近似升映射也精确解同一力。末次物理列使用 $h'H(h)$ 正源、同样的倒数、两逆、外乘及归一化，最后投影并付 $O(L^s)$ 的权。**不要误用负缺陷代替最后的物理列，也不要把用于更新的 $w$ 当成导数 $h'w$。**

## 五、峰值搜索和端点输入

- 当 $A>2\tau$，扫描至首个使 $i^{A-2\tau}\ge8\gamma^{-2}k^A$ 的正整数即可。其后各项至多 $k^{-A}/8$，而 $k$ 行至少 $k^{-A}/4$。无需对含半径的实数开非整数方次根。该扫描可能超出 $W$，但只需 $W^{O(1)}$ 次操作。$X\lesssim Q$ 与 $A\ge2$ 使所有必要的非线性载波 $L\le W$。无论如何必须把 $\rho$ 纳入最大值。
- 取 $D=W^B$，固定整数 $B>A+2\tau+5$。正负有理圆周参数 $(1-z^2+2iz)/(1+z^2)$，$z=j/D,\ |j|\le D$ 覆盖两半圆，弧向误差 $O(1/D)$。观测实对质量占比逐项向下取整；力范数误差 $\lesssim t W/D$、可用比例误差 $\lesssim W/D$，不增加支撑。沿观测线段的一次物理导数在 $c/L$ 条带的位移误差 $\lesssim L^{2\tau}t W/D$；列差 $\lesssim t W^{2\tau+2}/D$，相位和预算差 $O(W/D)$，因 $L^{-A}I_L^2\le1$。$t\rho\ge tk^{-A}/4\gtrsim W^{-A-1}$，故均在允许误差内。支持限制用 $m$ 对时只枚举不超过 $m$ 的正频率子集。连同隐藏相位、整数载波、列计算在内，运算数上界 $W^{C(N+1)}$ 或 $W^{C(m+1)}$，不是比特复杂度。
- $N=0$ 时 $\Lambda_0^s=\rho$，实际有限最大值可直接返回 $\rho$，无需迭代。$A=2\tau$ 可由额外输入 $\rho$ 解决，甚至相对精度 $O(t)$ 即足够。无附加信息时，固定统一算术类上确有障碍。低基底取所有部分商为 1 或 2 的不可数集，对其有统一 $\rho\lesssim1$。任意深处分母 $q$ 后插入 $\lfloor D_0 q^{\tau-1}\rfloor$ 后续商再接全 1，所有转数满足共同 $\gamma=c/D_0$，新 $\rho\gtrsim D_0^2$。包括 $\tau=1$ 取大固定数字。选 $D_0$ 使两组两倍近似区间正距分离。有限实程序的分支、整数部分、分母、根号在单实参数 $\omega$ 上逐层分成可数开区间，除可数孤立边点外终止路径局部解析。恒零分支包括根号零在内应单独保留。取不在例外集的原转数，插入序列趋于它，连续性矛盾。只在固定程序、共同参数和相同 $\gamma$ 下作结论，不能推断每个给定的已知转数都难以计算。要推广至真实风险的统一相对近似，说明统一估计常数、$t_0$ 只依赖固定指数和共同 $\gamma$。上述论证没有调用转数各自独有的阈值。

## 六、连续性和紧性所需的准确区分

$R=r-2\tau\ge1$。任意 $s\le R$ 的强范数连续性可由第一篇前缀收敛和局部一致小尾得到，因 $F_j\to F$ 蕴含输入尾一致小。并没有强连续性失效。若 $K_i=i^{s-r}d_i^{-2}\to0$，则前缀平方和 $o(B^A)$，从全局上界支配指数加权环，得到 $I_L=o(L^{A/2})$ 的改进形式。对真实前缀路径逐对积分，所有隐藏列为 $o(1)$，故 $B_N^s(t)/t\to0$ 对 $0<t\le t_0$ 一致；这在 $s<R$ 自动成立。亦可直接由第一篇局部波估计或其反演乘子估计重新证明，不能在固定 $t$ 时只看 $\Lambda+O(t\rho)$ 中 $\rho\to0$ 而忽略 $\Lambda$。每个有限前缀近似的参数域紧、输出连续，故在固定小闭球上一致连续且像相对紧，也可表述为坐标逐点拓扑到强输出的连续。

当 $\limsup K_q>0$，必有 $s=R$。取 $K_q\ge c_*>0$ 的无穷子列，零背景的正负端点给 $J_N^s(t)\gtrsim t$（允许阈值依赖 $c_*$），高载波输出每个固定 $q$ 行的加权模至少 $c t$，排除相对紧性和坐标逐点连续性。若还要否定固定小闭球的**强范数一致连续性**，单个隐藏谐波不够。可用以下同一高波、不同微小低波的试验。

令 $\ell(x)=\cos(2\pi x)$，$a=d_1^2/4$，$G_q=(a/q)\ell$，$b=t/2$。比较 $G_q+bH_{q,0}$ 与 $bH_{q,0}$，输入距离 $a/q\to0$，充分大时均在球中。第一篇低模解析性给 $h(G_q)=x-\ell/(4q)+O(q^{-2})$ 于固定条带，纯低位移在 $q$ 行指数小。由上文单对比较（$k=L=q$）高波增量等于其真实线性列乘 $b$ 加 $O(b^2)$ 于 $A^s$。以 1 代列中的斜率与倒数代价 $O(1/q)$，因 $q^{-A}q^{2\tau}\le1$。正指数在 $q$ 行趋于 $\mu=\int e(-\ell/4)$，其中 $|\mu|<1$；负指数在同一行趋于 0，可由分部积分或固定条带衰减。故两输出之差在 $q$ 行的加权模至少为
\[
 \tfrac b2 K_q |1-\mu|-O(b^2)-o_q(1).
\]
先取固定足够小 $t$ 再令 $q\to\infty$，下界 $\gtrsim t$。任意更大仍在存在半径内的球包含此小球。这个补证不需要旧 noncompact 中自由选择近似支持的附加结论。

## 七、实际核对

16:52:55.314–16:52:55.456 在内存用 Python -B 精确有理 Laurent 系数，按 $v=zW(x+v)$ 的形式递推与 Lagrange 式两路比较。将位移和 $w$ 同乘 $2\pi i$，使 $D e_k=k e_k$。两组非共轭输入规范前均值分别为 −4、−10，规范后全部 14 个系数阶均值为零且与独立递推一致，删除 $h'$ 的相应 14 个负控均被识别。另核 18 个指数端点组合。目录定位时确认第一篇无 reproduction 子目录，本证据使用下列自含脚本。没有执行第二篇全候选实程序、实际高维数值优化、整稿编译、形式化证明或独立重证第一篇全部定理。仅静态与代数检查，未发生证明返工。

```python
from fractions import Fraction as F
from math import factorial
def add(*P):
    z={}
    for p in P:
        for i,a in p.items():z[i]=z.get(i,0)+a
    return {i:a for i,a in z.items() if a}
def mul(p,q):
    z={}
    for i,a in p.items():
        for j,b in q.items():z[i+j]=z.get(i+j,0)+a*b
    return {i:a for i,a in z.items() if a}
def dif(p,n=1):
    return {i:a*i**n for i,a in p.items() if a*i**n}
def div(p,r):return {i:F(a,r) for i,a in p.items()}
def comp(P,V,m):
    z={};C=[{0:1}]+[{} for _ in range(m)]
    for r in range(m+1):
        z=add(z,div(mul(dif(P,r),C[m]),factorial(r)))
        C=[add(*(mul(V[i],C[j-i]) for i in range(1,j+1))) for j in range(m+1)]
    return z
for U,W in [({-1:2,1:-3},{1:2,-2:3}),({-1:-2,2:3},{-2:-2,1:1,2:1})]:
    A=add({0:1},dif(U))
    m0=mul(A,W)[0]
    W=add(W,{0:-m0})
    Wj={0:1}; V=[{}]
    for j in range(1,8):
        V.append(comp(W,V,j-1))
        Wj=mul(Wj,W)
        direct=add(V[j],comp(U,V,j))
        lag=div(dif(mul(A,Wj),j-1),factorial(j))
        assert direct==lag and 0 not in direct
        assert div(dif(Wj,j-1),factorial(j))!=direct
    print('mean before gauge',m0,'passed',j,'orders')
for tau in [1,2,5]:
 for A in [2*tau,2*tau+1,2*tau+4]:
    for r in [max(A,2*tau+1),max(A,2*tau+1)+3]:
        assert 1+2*tau-r<=0 and 2*tau-F(2,A)>0
        assert 2*(tau-1)+3-r<=0
        assert 2-F(1,A)>1 and A>1
print('18 scale endpoints passed')
```

记录写入于 2026-12-25T16:56:11.8239547+08:00
