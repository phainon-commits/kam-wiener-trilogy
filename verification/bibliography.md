# 书目核查

英文正文使用自带的 thebibliography。另附 [references.bib](../references.bib) 便于编辑。第一篇 14 条，第二篇 11 条，第三篇 12 条。相同键经空白归一后对应同一条引文，合计 22 条外部来源和 2 条系列内互引。first、second 保持匿名。Helfter 一文锁定 [v1](https://arxiv.org/abs/2609.15617v1)。

2026 年 12 月 25 日，按 DOI 从 Crossref 的公开书目记录读取 17 项，核对标题、卷号及可用的页码字段。初次有三条连接中断，重查均成功。书目信息与证明内容分别核查。逐条比较记录见 [检查数据](../checks/bibliography.json)。另用 Tectonic 的 BibTeX 与 amsplain 样式，从含全部键的测试源生成参考文献并读回第 1 至第 24 条。[编译记录](../checks/bibliography.log)和[测试源](../checks/entries.tex)随包给出。在同一文件夹中放置测试源和 references.bib 即可重做样式测试。

- [Brudnyi 和 Kalton 的论文首页](https://kaltonmemorial.missouri.edu/assets/docs/ca2000.pdf#page=1)印为 Y. A. Brudnyi，已在第一篇补齐首字母。
- [Lebedev，MathNet 的原卷期记录](https://www.mathnet.ru/eng/sm7639)给出 201 卷 12 期、2010 年、1811–1836 页。[Crossref 的记录](https://api.crossref.org/works/10.1070/SM2010v201n12ABEH004133)列出 2011 年的印行日期。正文按原卷期采用 2010 年。
- [Chavaudret 和 Marmi 的期刊页](https://www.aimsciences.org/article/doi/10.3934/dcds.2022009)给出 3077–3101 页。索引记录只给首个页码，已按期刊补全。
- [Sanders 的封面与正文](https://msp.org/pjm/1976/63-1/pjm-v63-n1-p21-p.pdf#page=3)支持署名 J. W. Sanders 以及加权 Sidon 范数的原始定义，定义位于印刷页 256。PDF 自带封面，按文件计数为第 3 页。
- 无 DOI 字段的另外四个外部来源核对了 [Bonetto 等人的期刊档案](https://www.numdam.org/item/ASNSP_1998_4_26_3_545_0/)、[Herman 第 II 卷](https://numdam.org/item/AST_1986__144__1_0/)、[Dover 的 Khinchin 版本](https://store.doverpublications.com/products/9780486696300)和 [Traub 等人的书目页](https://www.cs.columbia.edu/~henryk/html/body_information_based_complexity.htm)。

新颖性核查关注等价命题。按以下三个问题查阅各篇材料。

1. [固定转数的逐半径误差](../I/review/scope-zh.md)与[独立检索](../I/review/literature-independent.md)。
2. [有限 Fourier 信息的恢复半径](../II/review/scope-zh.md)与[Sol 的检索和算术复核](../II/review/sol-checks.md)。
3. [成对跳跃、前史和首项常数](../III/review/scope-zh.md)与[独立检索](../III/review/literature-independent.md)。

没有将 DOI 核对、没有直接搜到同名文章或有限复算通过解释为优先权证明。未向期刊、预印本服务器或外部审稿人发送稿件。
