# 不变圈的定量响应

广义标准映射的三篇英文研究稿与中文证明导读，2026 年 12 月 25 日。匿名写作，未代填作者、单位或基金信息。三篇按问题递进，第一、二篇可以各自独立阅读。第三篇用到第二篇的结果。

**建议从 [带书签的合订本](KAM-reading.pdf) 开始。** 目录中的六个页码区间都可点击。书签含英文稿各节和中文导读每页。下表是合订本的物理页码，各篇内部的编号和原版 PDF 一致。

| 篇目 | 正文 | 中文证明导读 | 原始文献与查新 |
|---|---|---|---|
| I　固定阶 Taylor 余项与最佳多项式逼近 | [英文 2–17](I/response.pdf) | [中文 18–25](I/guide-zh.pdf) | [对照记录](I/review/scope-zh.md) |
| II　已知有限 Fourier 系数时的不变圈恢复 | [英文 26–45](II/recovery.pdf) | [中文 46–55](II/guide-zh.pdf) | [对照记录](II/review/scope-zh.md) |
| III　成对跳跃、首项常数和更早的共振 | [英文 56–99](III/resonances.pdf) | [中文 100–116](III/guide-zh.pdf) | [对照记录](III/review/scope-zh.md) |

## 读定理前先确定范围

三篇研究实零均值外力 $F$。映射为 $y'=y+F(x)$，$x'=x+y'$。固定转数 $\omega$，用刚性转动的角度标记不变圈，研究归一化的水平位移 $u$。$A^r$ 表示以频率 $r$ 次幂为权的 Wiener 范数空间。正则性指标以外力为准，改用外力的周期原函数时指标要相应换算。

**I　多项式是否允许随半径变化？** 设 $d_q=|e^{2\pi\mathrm i q\omega}-1|$，$K_q=q^{s-r}d_q^{-2}$，$H_{n,q}=q^{n-1}K_q$。任意无理转数下，第 $n$ 阶形式系数有界等价于 $\sup H_{n,q}<\infty$，紧性等价于 $H_{n,q}\to0$。真解估计在定理 1.2、1.3 的存在和有界条件下成立。一阶须单查存在假设。较高阶的系数有界已给出所需存在条件。对任意事先固定的正整数次数，

\[
 R_n(t)\asymp t^n\sup_q H_{n,q}\min(1,tq),\qquad
 E_m(t)\asymp t\sup_q K_q\min(1,tq)^m .
\]

$R_n$ 是固定 Taylor 多项式在整球上的最坏误差，$E_m$ 允许按半径重选多项式。对有界型转数，三阶系数在 $r=s+4$ 已经有界，逐方向余项为 $o(t^3)$，整个单位球上的一致三阶 Peano 展开则要 $r>s+4$。另一个转数在特定半径序列上有 $E_3\asymp t^{17/5}$ 和 $R_3\asymp t^3$。参见 [第一篇说明](I/README.md)。

**II　只观察前 $N$ 个正频率及其共轭时，截断求解有多好？** 假设 $d_j\ge\gamma |j|^{-\tau}$，$\tau\ge1$，$r\ge2\tau+1$，$0\le s\le r-2\tau$。置 $k=N+1$ 及 $\rho_N=\sup_{j\ge k}K_j$。最小最坏误差 $J_N$ 与截断后重新求解的误差 $B_N$ 满足

\[
 t\Lambda_N(t)-Ct^2\rho_N\le J_N(t)\le B_N(t)
             \le t\Lambda_N(t)+Ct^2\rho_N .
\]

同一个主项对全部 $N$ 和足够小的 $t$ 有效。$\Lambda_N(t)$ 在允许的观测背景上用一对未知实频率作线性变化，按剩余预算计权。一般情况下主项仍涉及真实解。不能把它直接替换成只含相邻两个分母的公式。相对误差针对全局最坏情形。整类转数都满足 $J_N\asymp t\rho_N$ 的临界条件见定理 1.4，在 $\tau=2,s=0$ 时为 $r\ge2+\sqrt{14}$。单个转数的定理 6.2 另有范围。第 7 节使用精确实算术，端点需要说明尾部信息。参见 [第二篇说明](II/README.md)。

**III　多个早期频率能否绕过单频的公因数损失？** 固定 $r=5.01$，输出为 $A^0$。对满足定理 1.1 间隔条件的稀疏成对跳跃，第二跳 $P\le k\le Q$ 上任意数量的已知模都不能改变线性尾部的阶。定理 1.2 的相对余项包含 $P/k$，因此在 $P=o(k)$ 时才直接给出首项等价。特别在 $k$ 取最接近 $P^{26543/17525}$ 的整数、$t=P^{-0.004}$ 时，

\[
 J_N(t)\sim\frac{\mathcal K}{4\pi^2}P^{-5.1812},\qquad
 1.0562731440295<\frac{\mathcal K}{\varphi^4}<1.0563687475419,
 \quad\varphi=\frac{1+\sqrt5}{2}.
\]

这个比值是相对于线性尾部的极限增益。文中的 $\mathcal K$ 是已有的加权 Sidon 范数，给出了严格上下界。定理 1.3 则**另造一条固定转数**，其内部两组子序列有相同的末端尺度规律和越来越长的共同后缀。只有一组能让完整观测背景的误差比单观测波多出 $P^{3911/1402000}$。这里没有证明恰好两对观测频率就能做到。参见 [第三篇说明](III/README.md)。

## 版本、复核与复算

- 工作稿 I v3、II v3、III v1。三份英文稿的参考文献已写入正文。另给 [共用 BibTeX](references.bib)，含 22 个外部来源和 2 条匿名互引。[书目核查](verification/bibliography.md)记录版本和卷期差异。
- 主审 Astra 设计、整合、撰写并验收。Astra 的 fixed_audit25 和 boundary_audit25 独立审读、重算并起草部分证明。Sol 的 sol_verifier25 执行离线工具、证书、反例、查新及复验。原始报告在各篇 review 中，报告行号和散列指各次审查的稿本。三篇的 README 记录最终处理。[逐页导读核对](verification/guides-review.md)中列出的四组文字建议均已处理。
- [复算与覆盖范围](verification/README.zh.md)给出统一入口、原有测试的两个未达参考值项目及复核解释。解析证明尚未经外部同行评议，未做形式化证明。查新对照支持具体归属与差异，不保证优先权。
- 在总包解压目录运行下面两条命令，只需要 Python 3.10 或更高版本的标准库。首条核对交付文件，次条重跑八组有限复算。勿启用优化模式，代码中的断言是检查的一部分。

~~~text
python -B verification/contents.py
python -B verification/reproduce.py
~~~

## 编辑与编译

总包内 I、II、III 各保留可直接编译的单文件英文稿、中文导读和 modular 分件。原工作目录在各篇顶层以分件方式编辑，压缩包另行合并。英文入口为 [response.tex](I/response.tex)、[recovery.tex](II/recovery.tex)、[resonances.tex](III/resonances.tex)，中文均为 guide-zh.tex。在对应目录中用 XeLaTeX 编译两次或直至引用稳定，需要 AMS-LaTeX、geometry 和 hyperref，中文另用 xcolor。默认使用本机仿宋、黑体和微软雅黑，或在编译目录的上一层 _tmp 子目录提供合法取得的 simfang.ttf、simhei.ttf、msyh.ttc。也可在导言改用已安装的字体。成品 PDF 已嵌入所需字形。总包不含字体文件、TeX 发行版或旧工作区。
