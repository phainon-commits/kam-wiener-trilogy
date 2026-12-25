# 第三篇 · 更早的共振怎样改变不变圈的恢复误差

[英文论文](resonances.pdf) 和 [中文证明导读](guide-zh.pdf)。匿名研究稿，日期为 2026 年 12 月 25 日。本篇从第二篇的有限列估计和余类投影出发。第 2 节列出实际用到的结果。这里的输出范数是无权 Wiener 范数。第 1 节以后出现的 $s=7.01$ 是相位成本的次数。

## 三个结论的读法

1. 定理 1.1 固定一条转数。除了指定的稀疏成对跳跃，其余部分商为一，相邻两对还要满足延迟条件。对每个截止和每个足够小的半径，单观测频率类和无限制类的恢复误差同阶。第一跳可以有幂次放大，第二跳的整个区间服从线性尾部的阶。导读第 2 至 7 页解释最难的上界。
2. 定理 1.2 保留第二跳的首项。在 $P\le k=N+1\le Q$ 给出带 $O(P^{-2\cdot10^{-7}}+P/k)$ 的相对余项。要从中直接得到比值趋一，需 $P=o(k)$。半径参数 $T=tQ^3/P^r$ 的门槛约为 27.416，对应 $Q$ 附近行的贡献。低端项可能把它遮住。导读第 8 至 13 页含常数与过渡图。在 $k$ 取最接近 $P^{26543/17525}$ 的整数、$t=P^{-.004}$ 的序列上，最优恢复误差为 $\mathcal K P^{-5.1812}/(4\pi^2)$ 的渐近等价量。$\mathcal K$ 已有严格区间，未求闭式。
3. 定理 1.3 **另造一条固定转数**，在其内部比较两个子序列。两边的单观测波误差均与线性尾部同阶，完整误差之中一边多出 $P^{3911/1402000}$。导读第 14 至 16 页解释四个候选升映射。证明从四个候选中选一个再投影，未限制外力只能含四个频率。“单个未知频率对足够做下界”与“只有一个已知频率对”是两个不同条件。

## 独立复核及修订

Astra 主审确定证明结构、整合各节、撰写中英文稿与验收。Astra 的 fixed_audit25 和 boundary_audit25 分别重推关键论证并交叉审读。Sol 的 sol_verifier25 实施独立算术和复现检查、资料检索。未经过外部同行评议或形式化验证。

- [中心投影](review/integrated-central.md) 与 [历史反例](review/integrated-history.md) 核对快慢坐标、两次差分、连续删区与整数网格、两次抵消和最后的物理力投影。正文已标明求差的自变量及两项校正各自的作用。
- [主项与证书](review/integrated-profile.md) 和 [全半径过渡](review/integrated-transition.md) 分别复算锚定后的二次型、阈值、相对成本与负移位。正文明确中间升映射为实路径，所有列使用同一份隐藏预算。$k=Q$ 时负移位另用可行载波。对 $T$ 很小的情形不能把一个与预算无关的误差除以 $T$。
- [文献逐项对照](review/scope-zh.md) 与 [独立查新](review/literature-independent.md) 把加权 Sidon 范数、支撑公因子、平方根估计和本文的恢复命题分开。检索不支持优先权断言。
- review 子目录保留早期审读、反例与改稿建议，行号和散列对应各次审读的源码。早稿部分估计只覆盖原来那一个尺度。以上四份合稿复核和实际英文正文对应扩充后的定理。历史数据及其局限见 [Sol 的记录](review/sol-checks.md)。

## 可单独运行的复算

在论文目录用 Python 3.10 或更高版本，不加优化选项。以下入口只用标准库，均向标准输出写结果。

~~~text
python -B reproduction/check_cells.py
python -B reproduction/check_history.py --json
python -B reproduction/check_constant.py
python -B reproduction/check_transition.py
python -B reproduction/figure_profile.py
~~~

- 第一项检查 8 类共 256 个有理顶点组合、5 个余量与 18 个有限 Poisson 归一化对照。第二项检查 58 条严格幂次比较、5700 个整数单胞和 45 个四项交替恒等式。[前史复算](review/history-check.md) 中原有 JSON 尾行故障已修复。
- 第三项给出[双向有理证书](review/constant-check.md)，包括 305 条边和 30 个正主元。第四项[检查门槛](review/transition-check.md)、相位成本和过渡二次项。第五项打印导读第 10 页的 54 个数值点。区间证书与浮点作图分开。
- 归档的 replay_sol_iii.py 和 verify_sol_iii.py 的原始主入口还会检查旧研究目录的文件散列。总包的 verification/reproduce.py 单独调用后者的无文件依赖计算部分，复核存档结果。受限的有限验证不代替解析证明。

## 编译

压缩包内的两个单文件源稿可分别运行两次 XeLaTeX。modular 子目录保留分件。英文稿使用 AMS-LaTeX、geometry、hyperref。中文另需 xcolor 和本机有授权的仿宋、黑体、微软雅黑。可在编译目录的相对路径 ../_tmp/simfang.ttf、../_tmp/simhei.ttf、../_tmp/msyh.ttc 放置对应字体，或在导言换成已安装的中文字体。导读的图形以向量指令写入 PDF。没有打包字体文件，阅读成品 PDF 无需安装这些字体。
