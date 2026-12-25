# III · 独立公开文献复核

实施 Sol，最终验收 Astra。公开检索使用 Web，开始于 2026-12-25 09:33:51 UTC，主要结果于 09:36:21 UTC 查齐。查询采用公开术语及文献数据，未提交稿件或用未发表原句检索。

## 已有的相同对象

**加权 Sidon 范数。** Sanders 1976 年定义 1.0（印页 256）对紧阿贝尔群和频率集 \(\Delta\) 定义 \(\|W\|_\Delta\)，即在一致范数至多为一的三角多项式上，取 \(\sum_{\chi\in\Delta}|W(\chi)\widehat f(\chi)|\) 的上确界。取 \(G=\mathbb T\)、\(\Delta=\mathbb Z\)、\(W(\ell)=(\ell-\tau_g)^{-2}\)，就得到 III 的 \(\mathcal K\)。III 使用复值 \(L^\infty\)，这个定义域的变化没有改变常数。Fejér 平均保持单位球并逐项逼近 Fourier 系数，先固定任意有限频率集取极限，再扩张频率集即可。Sanders §1.2 中的 Parseval 上界也是本例的 \(\|W\|_2\) 上界。加权范数及该上界已有明确先例。本次材料未见黄金偏移的严格窄包围或这个常数作为 KAM 恢复首项的等价结果。[J. W. Sanders, Weighted Sidon sets, pp. 255–256](https://msp.org/pjm/1976/63-1/pjm-v63-n1-p21-p.pdf#page=2)

按归一 Haar 测度独立检验，\(\mathcal K=\sup_{|z_\ell|\le1}\|\sum_\ell W(\ell)z_\ell e^{2\pi i\ell x}\|_1\)。先对每个系数独立取相位，再对输入单位球用 \(L^\infty\)–\(L^1\) 对偶，绝对收敛允许无穷和。这说明只求固定相位卷积核的 \(L^1\) 范数只能直接给出一项候选值。即使查到相应微分逆算子的核公式，也仍须核对输出范数及相位上确界是否一致。

**余类 Fourier 投影。** 有限群字符正交直接给出 \(\Pi_{a\bmod P}f(x)=P^{-1}\sum_{j=0}^{P-1}e^{-2\pi i a j/P}f(x+j/P)\)。在 \(\mathcal A\) 上它是范数一投影，随后用频带截断得到带内质量。这一恒等式本身已有标准离散 Fourier 方法。III 要估计的量还要求 \(h\) 是实际观测力对应的归一化不变曲线 lift，取 \(e^{2\pi i Lh}\) 在 \(P\) 倍数的带内 \(\mathcal A\) 质量，并把背景的外力预算损耗计入恢复误差。查到的投影公式及以 Fourier 级数计算不变圈的共轭方程未给出该一致估计。后者的数值设置含固定映射和给定参数，观测任务及范数也不同。[UCSD DFT handout, p. 8](https://mathweb.ucsd.edu/~trshin/handouts/vSDMC/dft.pdf#page=8) · [Calleja–Canadell–Haro, Fourier 小除子方程与实现, p. 10](https://arxiv.org/pdf/2005.09754#page=10)

## 最接近的动力系统与恢复先例

**公因子和多频共振。** Berretti–Gentile 的广义半标准映射使用正 Fourier 指标，广义标准映射也纳入共轭负频。其 (2.15) 寻找最短的支撑标签非负和落入 \(q\mathbb Z\) 的次数，并用于控制复转数非切向趋向 \(p/q\) 时的缩放。只含标签 \(m>0\) 时，该最短次数恰为 \(q/\gcd(m,q)\)。第 4–5 节还比较真实对称谱与正谱的共振和缩放。因此公因子筛选、频率组合生成共振、实/复模型的区别均有直接先例。III 的单波背景周期可由唯一性推出，把 \(u(x+1/m)\) 与 \(u(x)\) 比较，再写 \(u(x)=v(mx)/m\)，得到 \(\Delta_{m\omega}v=m f(\mathrm{Id}+v)\)。带着待恢复载波 \(L\) 时是非齐次同余 \(L+mj\equiv0\pmod P\)，可解条件是 \(\gcd(m,P)\mid L\)，解的间距是 \(P/\gcd(m,P)\)。这一同余与旧文的齐次最短组合概念紧邻。本次所读旧文的缩放定理涉及固定解析外力下的复转数极限和 Lindstedt 解析性。要推出 III，还需控制实不变曲线的载波余类绝对质量与同观测外力对，实现剩余预算下的上、下界。[Berretti–Gentile, Non-universal behaviour of scaling properties for generalized semistandard and standard maps, §2](https://www.mat.uniroma3.it/users/gentile/ricerca/lavori/beg4.pdf#page=6) · [同文 §5](https://www.mat.uniroma3.it/users/gentile/ricerca/lavori/beg4.pdf#page=12) · [Gentile–van Erp, Breakdown of Lindstedt Expansion for Chaotic Maps](https://arxiv.org/abs/cond-mat/0407794)

**最优恢复。** Osipenko 已明确研究已知有限 Fourier 系数时的精确最优恢复，以及部分数据有误差时的恢复。在其周期例中，数据是被求导函数的 Fourier 系数，目标算子是固定线性微分算子，误差用 \(L_2\) 衡量。在 III，给定数据是外力的截断谱，目标是非线性解映射，误差用 \(\mathcal A^0\) 衡量。在零背景把 III 线性化时，单个未观测频率对给出对角下界，系数绝对和给出配套上界，剩下的是未观测指标上 \(j^{-r}d_j^{-2}\) 的上确界。这个线性中心和由连分数产生的小除子峰属于已有方法能处理的层次。同观测非零背景的算子变化及区间切换需另证。[Osipenko, Optimal Recovery of Linear Operators, §8](https://osipenko.rstu.ru/sbornikOs1.pdf#page=9) · [该论文的误差数据情形](https://osipenko.rstu.ru/sbornikOs1.pdf#page=12)

**前史和多频放大。** Berretti–Gentile 已证明标准映射 Lindstedt 收敛半径满足 \(|\log\rho(\omega)+2B(\omega)|\le C\)，其中 Bryuno 函数包含多尺度连分数信息。广义标准/半标准映射也已有频率组合导致非普适缩放的结果。因此“前史影响小除子问题”与“多频互作放大共振”均有确切近邻。III 的两段比较发生在同一固定实转数的两个子序列，两边 \(V/U\to1/\varphi\)，到 \(U\) 为止都有长度至少 \(\lfloor c\log U\rfloor\) 的全一后缀，并沿同一 \(P,Q,k,t\) 规则取样。两边单观测波恢复界均为 \(J_{\le1}(t)\asymp t\rho_N\)，而完整观测分支的误差量级在一边多出 \(P^{3911/1402000}\)。上述论文所测量的是复参数收敛半径或趋近有理点时的重标度共轭。本次没有看到含此类相同后缀、同一转数、同一恢复定义且带单波对照的定量定理。[Berretti–Gentile, Bryuno Function and the Standard Map](https://arxiv.org/abs/chao-dyn/9810035) · [Berretti–Gentile, 广义映射缩放定理](https://www.mat.uniroma3.it/users/gentile/ricerca/lavori/beg4.pdf#page=6)

## 检索边界

本轮覆盖 weighted Sidon / Fourier multipliers、Fourier optimal recovery、standard/semistandard maps、continued fractions、Lindstedt scaling 与余类投影。广义映射作者版 PDF 整页直开失败，随后通过网页工具返回的同一 PDF 页级文本核对了引言、(2.15)–(2.17) 和 §5。未见足以把上述 KAM 恢复首项、实际投影量的一致界或两段前史命题化成所读旧定理的证据。仍无法排除加权 Sidon 或复周期 Green 算子文献已经算出同一黄金权范数，也无法排除 KAM 可观测性、逆问题或未覆盖语言的文献中有等价定理。本记录支持精确归属及定理逐项对照，检索范围不支持最早性断言。
