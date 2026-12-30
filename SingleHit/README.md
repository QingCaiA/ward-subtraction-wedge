# An exact single-hit family of three-move subtraction games

最小最终周期只整除一个两步和的三步减法博弈无限族及其最早胜负起点

For integers h,k ≥ 2 set W = 6h + 5, a = kW + 2, b = 2a + 4 and c = b + W. In the ordinary game with moves a,b,c starting at heap zero, the common least eventual period of outcomes and Grundy values is H = a + c. Of the three pair sums only H is divisible by that period. The earliest onset for outcomes is ((h + 1)k + 6)H − (W − 13). We do not give a general formula for the Grundy onset or settle all single-hit cases. A period-90 cyclic example does not arise from heap zero.

Research software and technical report. The verification notes specify the scope of formal proofs, finite checks and written arguments. AI systems assisted with research, drafting and review. This record makes no claim of priority or human peer review.

QingCaiA · [Previous version](https://zenodo.org/records/25748965)

For equality of the two least periods, see [Theorem 1.1](https://arxiv.org/pdf/2612.36820#page=2). See also the separate [classification problem for purely periodic games](https://arxiv.org/abs/2609.05358).

## 报告与复算

每个目录可单独阅读。进入对应目录后运行表中的命令。软件包保留各阶段的记号，后续章节更新的结论优先。

|专题|正文|核验范围|离线检查|
|---|---|---|---|
|普通零堆的单命中族|[正文](Origins/研究结论.md)|[核验](Origins/验收.md)|`python -B -X utf8 audit.py` · `python -B -X utf8 check_games.py`|

表中命令复算有限数据或检查随附记录。完整 Lean 重编请按核验章节操作。原始报告内的验收次数指研究阶段。此版逐文件核对所附 Lean 源码，未重新执行全部内核重放。原始验收日志中的本机路径已作替换。涉及脚本默认值与日志路径变动时，PublicNormalization.json 给出变更前后的散列。内部审查对话不随包分发。

For a rebuild, set R41_LEAN to the absolute path of the matching Lean 4.36.0 executable.

Upstream notices and licences are retained in their respective directories. See also the licence information in the associated Zenodo record.
