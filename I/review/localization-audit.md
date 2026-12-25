# Paper I 局部双逆和全次数推广独立复核

Astra / fixed_audit25，2026-12-25 新加坡时间 16:36:57 开始，16:37:03 首次清点 papers/I 与 review。主审 Astra 另作验收。核对的 SHA256 前缀为 localization.tex 5B6CC92ECD1C，coefficients.tex 989A8FD303F0，iteration.tex CCE035DF8A13，review/extension.md BC9FCCDC34B9，新增 radius.tex 9AE32D9F6296，introduction.tex BC62EBB39C7A。后文按实际方程标签定位，未改正文。

**结论**　在 (E)、$\sup K_q<\infty$ 下，支持将 best 定理改为每个固定整数 $m\ge1$，常数和充分小半径可依赖 $m$。局部响应、复参数上下界、全多项式证书和截断尾插值均闭合。这里的 $m>A$ 不要求 $P_m$ 在无限维输入上有界。最初看到的 introduction.tex 仍写 $m\le A$，且末句只说常型可取全次数，需和终稿同步。系数、局部引理、半径公式之间没有循环。以下逐项给出反例探测和理由。

## 1. 低行与两次求逆

用 $X$ 表示块上界，$J=L/\nu\ge1$。若 $q\le8X<q^+$ 且 $q\ge\nu$，正负行差至多 $2X<q^+$，故按距离排序给 $C d_q^{-2}\lesssim Z^2(X/L)^A$。即使这一块含 $|i|<\nu/4$ 的行，此法仍覆盖它们。若 $q<\nu$，令 $l=\lceil\nu/q\rceil$，则 $q^+>8X$、$lq<2\nu$，$d_{lq}^{-1}\le 2^{A/2}Z_0$ 而 $d_{lq}^{-1}\gtrsim q^+/l\gtrsim q$。非倍数由有理逼近得 $d_i^{-1}\lesssim q$。倍数 $i=u q$ 满足 $|u|\|q\omega\|<1/8$，从而 $d_i^{-1}\lesssim Z_0\nu/|i|$。这也可以直接对任意 $0<|i|<\nu$ 用 $\lceil\nu/|i|\rceil$ 倍得到。故 $S$ 只可能出现在首块，$B$ 包含的倍数仍有 $d_i^{-1}\lesssim Z_0$。实数 $\nu$ 不必整取，首分母重复 1 取后者正确。

写 $F=e_p\circ u$, $f=e_p F$, $b=h'f$。由 $f'=2\pi\mathrm i p\,b$，$\widehat b(i)=(i/p)\widehat f(i)$ 对负 $p$ 和复背景同样成立。$\|F'\|_\infty\lesssim L/\nu=J$ 是条带估计。两边界线 Parseval 给加权二次和，Cauchy–Schwarz 给 $\|f\|_{\rm strip,A}+\|b\|_{\rm strip,A}\lesssim\sqrt J$，对 $b$ 用乘 $h'$ 即可。又因 $|i-p|\ge L/4$，小行上 $\|\widehat f\|_2\lesssim J/L=1/\nu$，乘 $1/|i|$ 后求和仍 $\lesssim1/\nu$。不存在对数因子。

$Z_0/Z=J^{-A/2}$ 是准确恒等式。$A\ge2$ 使 $Z_0\sqrt J\le Z$。第一逆在 $S$ 上至多 $C Z_0J^{-1}\sqrt J$；未改行的双逆在 $S$ 上至多
\[
 C Z_0^2\nu^2 L^{-1}\sum_{0<|i|<\nu/4}|\widehat f(i)|/|i|
 \lesssim Z_0^2/J.
\]
此处一次 $i/p$ 消去一个逆的 $1/|i|$，另一个由小行平方和支付，不能把 $i/p$ 用两次。$G$ 的第二逆只需 Wiener 到 Wiener，$B$ 的第二逆成本 $O(Z_0)$。令 $C_h=(h'h'_+)^{-1}$，$z=I_-b$。由 $\langle z\rangle=0$，$c_1=-\langle(C_h-1)z\rangle/\langle C_h\rangle=O(Z/\nu)$。故 $C_h(z+c_1)-z$ 的范数是 $O(Z/\nu)$，即使正负指数混合或进入 $S$，剩余任意数据的一次逆至多 $C Z\nu$。因此乘积为 $O(Z^2)$，不需要假定变行项仍有 $i/p$。最终减 $\langle h'w_0\rangle$、乘 $h'$ 都有界。把 $c/L$ 均分给两次逆和最终权重即得 $L^s Z^2=L^r\Phi(\nu)$。

**确实会失败的放宽。** 在 extension §5 的 $q^+\asymp q^2$ 序列用 $A=r=8,s=0$、$\nu=L=q^{5/4}$。若允许任意条带有界源，取 $h=x$ 和 $g=e_q$。则 $q<\nu/4$ 最终成立，$\|\mathcal J_h g\|_0\asymp q^4$，但 $Z^2\asymp q^{7/2}$。这里 $\Phi(L)\asymp q^{-13/2}$：$[L,q^+/2]$ 的非倍数由 $d_i^{-1}\lesssim q$ 控制，倍数 $lq$ 上为 $\asymp q^{-4}l^{-10}$，$l\gtrsim q^{1/4}$；$[q^+/2,q^+)$ 用 $d_i^{-1}\lesssim q^2$，以后的分母权至多 $O(q^{-8})$。因此局部命题必须保留真实高频波条件，当前版本已保留。

## 2. 正规化、复参数和跨壳

- coefficients 的逆满足 $h'J_h\mathcal J_hg=\mathcal P(h'g)$，对 $e_p\circ h$ 加权均值因周期原函数消失。齐次通量常数除以 $h'h'_+$ 后须均值零，小斜率使其倒数均值非零，故唯一归一化导数成立。标记核中若另一大标签出现，它必在低阶 $u$ 或 $u'$ 的非平凡系数内，包括标量均值的展开，因而尾上界可用一次归纳改进。若其余总频量不足 $M/2$，含标记的两次逆直接处在 $[M/2,jM]$，零行被删除。反向用 $(2n+1)q$ 的载波保证截断输入与输出都越界。各阶插值需要的双向尾成立。
- iteration 的 $(\mathrm{id}-w)^{-1}$ 消去新旧力差；$B_\pm w'$ 与 $\delta_\pm$ 的乘积是 $O(e^2\sigma^{-2\tau_0-1})$。保留 $Y_0$ 的平方递推保持初始壳质量。末壳从独立于 $\theta$ 的真前缀出发，$|\theta|<2$ 仅放大初始缺陷至多两倍，缩小 $t_0,c_0$ 后统一成立。对实 $\lambda=t$、实 $\theta$ 按实性估指数，对复 $|\lambda|\le c_0/L$ 用位移 $O(1/L)$。实大 $tL$ 时不要求整个复 $\theta$ 圆盘都满足实性估计，只需迭代全纯且实路径上有波估计。故 $\partial_\theta u=\mathcal J_h(\lambda g_L\circ h)$，在 $\theta=0$ 恰为前缀作初值的零改正，积分精确给 $W_L$。
- 下界双圆盘 $\nu=\min(q,1/t)$，$|\alpha|\le c_1/q,\ |\beta|\le c_2/\nu$。低解取第一壳的固定条带即可，因 $q>2m\ge2$，$2\beta_0/q<\beta_0$。新增位移 $\lesssim|\beta|q^{2\tau_0-r}\le|\beta|/q$，新增斜率 $\lesssim|\beta|$，包括 $r=2\tau_0+1$。故复参数上 $q\|u\|=O(1)$、$\|u'\|=O(1/\nu)$，足以处理正负波。无需错误假设 $q|\beta|\lesssim1$。常数半径的复 $\beta$ 圆盘本身不能在临界情形保证局部斜率界，现有缩放正确。对实节点由接触唯一性识别分支，复圆盘则只需同一个构造在 0 的系数，毋须全球复杂解析性。

## 3. 任意固定次数与反例

$M=M_m(t)$，(Phi-M) 成立因为 $\min(1,t\nu)=\min(1,tL)$。复圆盘半径 $c_0/L$ 用于 $W_L/\lambda$，余项次幂为 $m$，乘回 $t$ 后恰为 $C_mt a_L M$；较大壳 $tL>c_*$ 直接计入丢失项。低壳在有限输入截断上伸成连续实多项式，无须 $P_m$ 的无截断有界性。方向 $f$ 可取 $F/t$，适用于整个闭球。

$q>2m$ 分支中由 $\Phi(\nu)\le M\min(1,tq)^{-m}\le 2K_q$，解析商有统一 $A^s$ 上界。差分后剩下 $i\ge m,\ j\ge1$，商的 Cauchy 权是 $R_\alpha^{-i}R_\beta^{1-j}$，没有多出的 $R_\beta^{-1}$。$(m,1)$ 的星形项各树同相，插值权给 $m!h^m k$。其余项以 $h^m k q^m K_q$ 归一化后为 $O_m(mh/R_\alpha+k/R_\beta)$，因 $hq\le\kappa$ 且 $t\nu\le1$，固定小 $\kappa$ 一次支付。$q\le2m$ 的单余弦输入最高正频同相给 $t^{m+1}$，和 $M\lesssim_m t^m$ 匹配。任意次数的多项式可随半径改变且允许常数项，测试点不依赖它。没有随次数统一的结论。

extension §5 的反例有效。$q^+\asymp q^2$ 满足 (E) 的 $\tau_0=2$，$r=8$ 留余量；$t=q^{-5/4}$ 时 $m=12$ 的分母包络 $\asymp q^{-7}$，倍数 $\lfloor q^{1/4}\rfloor q$ 的权 $\asymp q^{-13/2}$。这否定了任意次数均只取分母。它并不声称所有 $m>A$ 都失败。另有一个不用连分数的推论：**当 $m\ge A+2$，$M_m(t)\asymp\Phi(1/t)$**。对 $q<1/t$ 取 $l=\lceil 1/(tq)\rceil$，$K_{lq}\ge l^{-A-2}K_q\ge 2^{-A-2}(tq)^{A+2}K_q$，其余候选本来就在尾部。故次数增至该阈值后再增加不能改善量阶。这与 review/reduction.md 的候选行选择相容。

## 4. 新增 radius.tex 后半与 Taylor 比较

固定 $n$，(H) 蕴含各 $P_j$ 有界且 $\sup K<\infty$；$n=1$ 另用 (E)。令 $P_t=T_n\circ\Pi_{L_*}$ 且 $B_n=\|T_n-P_t\|_{\mathrm{ball}(t)}$。$R_n\ge E_n\gtrsim tM_n$，$B_n\le R_n+C tM_n\lesssim R_n$，反向 $R_n\le B_n+C tM_n$。这是独立于 Taylor 余项定理的上下夹逼。对 $z\mapsto T_n(ztf)-P_t(ztf)$ 作固定点插值，零次项消失；只取最高次亦可用步长 $1/n$ 的 $n$ 阶差分，得到
\[
 t^n b_{n,L_*}\le 2^n n^n B_n/n!,\qquad
 B_n\le\sum_{j=1}^n t^j b_{j,L_*}\lesssim t^n b_{n,L_*}.
\]
后式因 $q>L_*$ 时 $tq\ge c_*/2$，低阶只损失固定倍数。$L_*\le c_*/t<1/t$，对尾中每个 $q$ 乘固定整数 $l>2/c_*$ 就有 $lq>1/t$ 且 $H_{n,lq}\ge l^{-(A-n+1)-2}H_{n,q}$。因此可以替成严格尾 $b_{n,\lfloor1/t\rfloor}$。逐行恒等式为
\[
 t^n q^{n-1}\min(1,tq)
 =\max\{t\min(1,tq)^n,\ t^n q^{n-1}\mathbf 1_{q>1/t}\}.
\]
乘 $K_q$ 取上确界后即 (key)，含 $tq=1$ 以及 $n=1$。因此无需另设大 $tq$ 论证。**表述建议** 将 “excess scale” 改为 “The largest possible contribution from retaining the discarded Taylor terms is measured by the highest coefficient tail.” 更直接可写 $B_n\asymp t^n\sup_{q>1/t}H_{n,q}$。现有比较没有证明数值差 $R_n-E_n$ 总与此项同阶。

紧集上的 Peano 余项依赖 $\ell^1$ 壳尾在紧集上一致趋零，不能推广到一般有界集。小 $o$、分数阶和小解析力试验均闭合，末项试验通过 $F_\lambda=\lambda f+O_f(\lambda^{n+1})$ 沿每个固定有限多项式方向识别任意假想 jet，既无 Liouville 存在性预设也无循环。可选精简：若全文后部没有其他依赖，单为这三个主定理可省去 iteration 的一般 $(a,b,V)$ 精细更新。由 (wl-local) 及 $\Phi(\nu)\le(\sup H_{n,q})\nu^{1-n}$，复圆盘取 $\nu=L$（直接用波命题，或在 (wl-local) 中取辅助半径 $1/L$），实高壳取 $\nu=\min(L,1/t)$，同样给紧集 Peano 的低阶 Cauchy 界与高壳 $C t^n a_L$ 真增量。$A^s$ 收敛则由 $\Phi\le\sup K$。现稿保留精细版本亦正确。

## 5. 本地检查范围

16:38:43.109–16:38:43.241，Python -B 内存脚本。令复低扰动 $h=x+\epsilon e_{i-p}$，对实际 Jacobi 通量解在 $\epsilon=0$ 求一阶变化，除 $2\pi\mathrm i$ 后分为对角、变行和外乘三项，与由真实力 $F=(\Delta u)\circ h^{-1}$ 直接对方程求导的结果比较。选 $34/55$ 后接大部分商 55，$L=\nu=256$ 时 $q=55<\nu/4$，检验正负小行与正负载波，1008 项最大归一化差 $7.21\cdot10^{-11}$ 以下。去掉 $i/p$ 的负控在 824 项给出大于 $10^{-4}$ 的差。另有精确分数最高次插值 63 项，逐行半径等式 1480 项均通过。本轮未运行整稿编译、实际无限维求解或形式化证明。解析估计由以上推导负责，数值检查仅用于检测符号、界面和漏因子。未改旧稿，无失败返工。

```python
from math import sqrt,remainder,pi,comb,factorial
from cmath import exp
from fractions import Fraction
zeta=(sqrt(5)-1)/2
# Fibonacci 34/55, 21/34 followed by partial quotient 55
w=(34*(55+zeta)+21)/(55*(55+zeta)+34)
def e(i): return exp(2j*pi*remainder(i*w,1.0))
def invp(i):return 1/(e(i)-1)
def invm(i):return 1/(1-e(-i))
def A(i):return 1/abs(e(i)-1)**2
worst=bad=count=0
for p in (137,191,220,251,-137,-191,-220,-251):
 for i in range(-63,64):
    if not i: continue
    n=i-p
    diag=i*invp(i)*invm(i)
    moved=-n*(1+e(n))*invp(i)*invm(p)
    outer=n*invp(p)*invm(p)
    rhs=-A(i)*(p+n*A(p)/A(n))
    scale=max(1,abs(diag),abs(moved),abs(outer),abs(rhs))
    rel=abs(diag+moved+outer-rhs)/scale
    wrong=abs((p-i)*invp(i)*invm(i))/scale
    worst=max(worst,rel)
    bad+=int(wrong>1e-4)
    count+=1
assert worst<1e-8 and bad>100
print(count,worst,bad)
# Exact finite-difference isolation of the leading homogeneous term
cases=0
for n in [1,2,3,4,5,8,11,12,17]:
 for j in range(1,n+1):
    c=sum((-1)**(n-k)*comb(n,k)*Fraction(k,n)**j for k in range(n+1))
    assert c==(Fraction(factorial(n),n**n) if j==n else 0)
    cases+=1
print('interpolation',cases)
# Exhaust both sides of the t q = 1 interface including exact equality
cases=0
for n in [1,2,3,5,7]:
 for x in [Fraction(1,2),Fraction(1,8),Fraction(7,37),Fraction(2,11)]:
    for q in range(1,75):
        left=x**n*q**(n-1)*min(1,x*q)
        right=max(x*min(1,(x*q)**n), x**n*q**(n-1)*int(q>1//x))
        assert left==right
        cases+=1
print('radius', cases)

```

记录写入于 2026-12-25T16:40:43.6186063+08:00
