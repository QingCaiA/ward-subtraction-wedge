# 查新报告与主张边界

**2026 年 12 月 24 日文献补注**　Low 的后发定理给出普通三步游戏的一般周期相等性。本项在指定参数域内给出共同周期 a+c、两个前周期及极值三元组。Jo 的另一族满足 b > 3a。 [来源与原文](README.md)

核对日期为北京时间 2026 年 12 月 13 日。下文的“未见”限定在本次检索到并能核对的材料。没有认定全球数学优先权、证明方法优先权或首次 Lean 形式化。论文尚未经过同行评审。

## 1　原始问题及时间

**二值胜负序列。** [Achim Flammenkamp 的德文博士论文](https://wwwhomes.uni-bielefeld.de/achim/diss.ps.gz)是压缩 PostScript，封面为 1996 年 11 月，[作者目录](https://wwwhomes.uni-bielefeld.de/cgi-bin/cgiwrap/achim/index.cgi)将博士论文列在 1997 年 1 月。印刷页 2–3 的定义 2、3 使用最小周期与最短前周期。印刷页 6 的 Vermutung 6 对三步 $a<b<c,\ c\ne a+b$ 的第一项给出 $q_O<bc$，另有周期的整除及 gcd 条件。印刷页 90 讨论求三步周期与前周期的显式描述。本文只把适用的条目与本区域逐项对应，不将它的二值结果直接套到 SG 值。

**SG 序列。** [Mark Daniel Ward，arXiv:1606.04029，提交记录](https://arxiv.org/abs/1606.04029)可核到 2016 年 6 月 8 日，PDF 标题页的排版日期为 2018 年 10 月 28 日。[第 2 页猜想 1](https://arxiv.org/pdf/1606.04029#page=2)的 Case II 针对正整数 $a<b<c,\ c\ne a+b$，无互素限制。所求 $p$ 整除 $a+b,a+c,b+c$ 中至少一个，且恰为被整除各项的 gcd。原文用最终周期的措辞，这里取最小正最终周期。我们的充要条件还处理其全部正倍数。Ward 没有在这个猜想中给出前周期上界、窗口长度或逐截断最大值。上述日期不用于给本次特定参数域和极值问题定年。

## 2　最接近的覆盖范围

| 来源 | 先前工作和本次区别 |
|---|---|
| [Ward，2016](https://arxiv.org/pdf/1606.04029#page=2)，[Benesh 等，AofA 2018，第 8:2 页](https://drops.dagstuhl.de/storage/00lipics/lipics-vol110-aofa2018/LIPIcs.AofA.2018.8/LIPIcs.AofA.2018.8.pdf#page=2) | 分别报告至最大步长 4096、16384 的核查或计算。小例子的周期已有计算先例。本次命题的商、余数参数和步长上限均不设计算截断。 |
| [REUF，2021 年稿，第 366–384 行](https://github.com/ZacharyHenderson111/AIM2024/blob/0083e70bc0145e1aaef2cd77fa72fef20557fa6f/CollectiveNotes/oldVerifiedCases/verifiedcases11Dec2021.tex#L366-L384)，[2024 年 7 月总结，第 1329–1339 行](https://github.com/ZacharyHenderson111/AIM2024/blob/0083e70bc0145e1aaef2cd77fa72fef20557fa6f/AIMsummarypaper/AIMJuly2024summary.tex#L1329-L1339) | 前者有相邻的 $c-b\le b-2a$，后者将 middle-left 的 $t=0$ 留作待处理。这里 $c-b>2(b-2a)$，还附有商余限制。稿件日期与网站收录时间应区分。 |
| [Shenxing Zhang，TCS 2024，命题 2.5、3.1、4.1 与定理 6.3](https://zhangshenxing.github.io/publications/Zhang2024tcs%20On%20the%20linearity%20of%20the%20periods%20of%20subtraction%20games.pdf) | 有 $b=2a$、较小步长形成区间等计算。与取等族接近的 $b=2a+1$ 结果用 $c=(3a+1)t-1\ge3a$。已有按 $a+c$ 分行计算前周期的方法。 |
| [Moriwaki，2026 年 6 月 10 日，定理 3](https://arxiv.org/pdf/2606.11658#page=10) | 归一化后讨论 $a\le b\le2a$ 的纯周期和障碍。当前区域在 $b>2a$ 一侧。 |
| [Manabe，2026 年 9 月 4 日，v3 修订于 12 月 8 日](https://arxiv.org/abs/2609.05358)，[引理 52(ii)](https://arxiv.org/pdf/2609.05358v3#page=27)，[定理 54](https://arxiv.org/pdf/2609.05358v3#page=32) | 纯周期分类已经排除了本区域的纯性。用其记号有 $b=2a+x,\ h=c-b>x$，小步商为偶数 2。伸缩见其引理 4。摘要明确指出一般正前周期情形的最小最终周期未由该分类决定。本次不将正前周期的存在归为新发现。 |
| [QingCaiA，2026 年 12 月 12 日，228a69b](https://github.com/QingCaiA/ward-subtraction-transients/tree/228a69ba4268e95e60ddf1ecb93e5c8a72153f03)，[此前的上区间研究](https://github.com/QingCaiA/subtraction-intervals/tree/2c354f5fbae4824e0779736646f04a87c36da093) | 前一项目是 $y=x$ 直线，共同周期按分支为 $2x$ 或 $P$。上区间项目研究填满 $[b,c]$ 及部分相同的裸三步。本文专门处理 $y>x$ 且 $r\le x$ 的裸三步，共同最小周期为 $a+c$。无旧项目代码或二进制依赖。 |

[REUF 的程序](https://github.com/ZacharyHenderson111/AIM2024/blob/0083e70bc0145e1aaef2cd77fa72fef20557fa6f/ProgramTools/newrecursiveclassifier.cpp#L741-L761)已把 $p=a+c$ 作为蓝色类别。[2018 报告讲义](https://github.com/ZacharyHenderson111/AIM2024/blob/0083e70bc0145e1aaef2cd77fa72fef20557fa6f/AIM2024slides/MDWAofA2018.tex#L1042-L1098)已有最大前周期除以 $c^2$ 的图和几何线索。检索时以其三射线 $(1,3,4),(1,2,2),(1,2,3)$ 及坐标 $(x,a-x-y,y)$ 比对，也使用 [`cone`](Families.lean) 给出的三条随 $k$ 变化的边界射线。候选周期、三角区几何和缩放图均有先例。查到的这些材料没有给出本文所有入选游戏的最小性、最早起点和逐上限极值证明。

## 3　逐项判断

**周期、前周期和延迟。** [Cairns 与 Ho，2010，定理 2(c)](https://ajc.maths.uq.edu.au/pdf/48/ajc_v48_p213.pdf#page=5)、[Ho，2012 年预印本，2014 年 v3，定理 5](https://arxiv.org/pdf/1202.2986v3#page=12)及 [Zhang，定理 6.3](https://zhangshenxing.github.io/publications/Zhang2024tcs%20On%20the%20linearity%20of%20the%20periods%20of%20subtraction%20games.pdf#page=9)已有别的二次前周期族，涉及 $(a,a+2,2a+3)$ 或 $(a,2a+1,3a)$ 及推广。[Eriksson，2026 年 11 月 28 日，定理 3.1](https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/versions/v1/)有同时处理两序列和起点差的余数分类，针对最小步为 1 的另一族。该稿未同行评审。[Oke 的研究列表](https://tnoke2000.github.io/Research.html)列有最终二周期三步博弈的草稿，未取得公开正文。本文 $H>2$。本次未见更早证明覆盖本域完整 SG 词、两支精确起点及起点差 $a$、$a+b$ 的组合。

**二次界、等号与逐上限极值。** Flammenkamp 论文印刷页 13–14 已列三步胜负前周期的计算纪录和单参数候选族。其 $(5n-2,10n-3,10n+2)$ 有 $W=5,\ x=1,\ r=4$，在本域之外。[Larsson 与 Saha，2025，第 27 页](https://library.slmath.org/books/Book71/files/GONC6-02.pdf#page=3)还讨论 $(5n-2,5n+3,10n+2)$ 的 $45n^2-1$ 候选。本域的 $1/4$ 不能外推为所有三步的最大系数。贡献候选是八条含低次项的取等刻画，以及针对所有 $c\le N$ 的四项极值、$N=21$ 的并列与相邻两族的差值。在检索范围内没有查到这套纪录公式。此前几何图或有限表可能已隐含个别取值。

**窗口长度。** 有限减法集由最近若干项决定下一项是经典论证，可比较 [Larsson 与 Saha，第 29 页](https://library.slmath.org/books/Book71/files/GONC6-02.pdf#page=5)及 [Zhang，第 1 页](https://zhangshenxing.github.io/publications/Zhang2024tcs%20On%20the%20linearity%20of%20the%20periods%20of%20subtraction%20games.pdf#page=1)。在已知最小起点和周期之后，$T=q+p+c$ 也是直接推论。本域的额外信息是移位 $a+c$ 在第 $k-1$ 块中恰有两个长度为 $r$ 的胜负差异区间。$r=1$ 时，每个游戏都给出长度 $c-1$ 的错误周期信号。未见同一差异区间定理。未声称其他游戏没有短窗口反例。

**四步与其他周期研究。** [Zhao、Zhang、Shi，2026 年 11 月 11 日](https://arxiv.org/abs/2611.28065)与 [Pan，2026 年 11 月 23 日，v2 于 28 日](https://arxiv.org/abs/2611.31336)研究固定基础集合再加一步，包含二次量级、不同序列的周期或起点差异和 Lean 验证。这里的三步随参数一起变化。更多步长引起的超多项式或指数周期不属于本稿的问题。

## 4　方法先例与形式化先例

mex 递推、把长序列按周期候选分行、余数分析、通过尾部的局部特征排除短周期、利用最后一次不匹配决定起点，均有先例。本稿以 $P,P,P+y-x$ 的三段倒列处理每个 $H$ 块，并用四个位置识别尾词中唯一的模 $H$ 剩余类。没有证据断言这些手段或组合在全球首次出现。

公开的形式化先例包括 [Manabe v3 的附件](https://arxiv.org/abs/2609.05358v3)、[Haofan Zhang，2026 年 11 月的纯周期工作](https://github.com/Z-bitlance/three-move-subtraction-periods/blob/37543c1d9bf0dfbb6240117d73ce1230ab249987/anc/SubtractionPeriods.lean)、[Cameron Lyons 的正前周期代码](https://github.com/Cameron-Lyons/formal-math-lab/tree/8699f07af4bfff18b07f6d4c4f38e73df1ee3e4f/combinatorics/manabe-subtraction)，后者涉及 $(3,8,11k+1)$ 与 $(3,8,11k+7)$。还对比了 [aomussi 的三步问题](https://github.com/aomussi/ai-math-open-problems/tree/main/results/three-move-subtraction-games)和 [LuminaBench 的连续参数起点问题](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/subtraction-nim-onset)。公开代码已有纯周期和正前周期两类前例。本文没有检出同域同量词的 Lean 证明，亦没有重放每个外部项目。自己的[重放日志](verification.txt)只支持这里的形式声明。

## 5　检索方法与限制

选题前核对原猜想、近期预印本和相邻项目。定理成形后按结论复查论文、参考文献和后续引用线索、学位论文、研究组手稿、公开代码及 README。重点用过以下查询及其变体。

* three-move / three-rule / three-element subtraction, subtraction Nim, Ward Case II, non-additive, pair sums, gcd, blue region, REUF, middle-left, pure / positive preperiod, transient, Vorperiode, Vorperiodenlänge, Flammenkamp.
* $(a,2a+1,2a+4)$、$(3k,6k+1,6k+4)$、$9k+4$、$(8,17,21)$、$(8,17,20)$、差分参数 $b-2a,\ c-b$、分段多项式和候选三射线。
* maximal / longest preperiod, preperiod records, quadratic onset, sharp window, shift register, losing positions, lag, first repeated state, prefix, SG versus outcome, ultimately bipartite.
* GitHub 官方公开代码检索中复查了 `"subtraction games" "preperiod" language:Lean`、`"subtraction" "Ward" "nim" language:Lean`、`"Flammenkamp" "subtraction" language:Lean` 和取等族。精确组合查询未返回匹配，已知的相邻仓库表明这种检索有明显漏检风险。另按项目名、说明、历史提交和可访问源码比对。

OpenAlex 和 Semantic Scholar 部分引用查询遭遇限流。可访问的引用链、代码索引和预印本清单都不完整。最近上传未编入索引的成果、异名参数化、其他语言材料、未公开研究和未检查的程序分支均可能包含相同或更强的定理。本文的判断为有明确比较范围的候选进展，欢迎以更早的原始材料修正。
