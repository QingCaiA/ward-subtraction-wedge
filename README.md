# Periods, pair sums and first repeats in three-move games

**[Lean supplement · Three-move subtraction games: Lean formulas for the earliest repetitions](Onsets/README.md)**

胜负字与 SG 字的两个最早起点，另含无界宽度族、宽九族及联合前缀限制。

In the stated region of three-move games the earliest repetition indices for outcomes and Grundy values are given by two maxima. Further results concern an unbounded family and a particular family with c-b equal to nine. The general single-hit identity remains outside this proof.

Lean supplement. AI systems assisted the research and verification. No claim of human peer review or priority is made.


In normal play on one heap with moves a < b < c, let p be the common least eventual period of outcomes and Grundy values. Write x = b − 2a, W = c − b and b − a = kW + r with 0 ≤ r < W. The results below have different parameter ranges.

**三步长减法博弈的周期、两两和与重复起点**　单堆正常玩法中，p 表示胜负与 Grundy 序列共同的最小最终周期。各项研究分别限定参数范围，只有一个两两和被 p 整除的一般情形仍未解决。

| Study · 专题 | Scope · 适用范围 |
| --- | --- |
| [Exact preperiods · 精确前周期](#base-results) | For 0 < 2x < W, k ≥ 2 and r ≤ x, p = a + c. Both preperiods and the maximizers at each cutoff are known in this region.<br>当 0 < 2x < W、k ≥ 2 且 r ≤ x 时，p = a + c。给出两条序列的前周期和各截断下的极值三元组。 |
| [Pair sums · 两两和整除](PairSums/README.md) | For 0 < 2x < W, k ≥ 2 and x < r < W, if p divides at least two pair sums, it equals the gcd of the sums it divides. The general single-sum case remains open.<br>当 0 < 2x < W、k ≥ 2 且 x < r < W 时，若 p 整除至少两个两两和，p 等于所有被它整除的两两和的最大公约数。 |
| [Cycle counts · 闭路计数](PeriodCircuits/README.md) | Counts cycles in the single-sum case in the stated region and gives two period results under separate hypotheses.<br>在指定区域内对单个和被整除的情形计数，另给出两项前提不同的周期结果。 |
| [One divisible sum · 单个可整除的和](SingleHit/README.md) | A specific infinite family has p = a + c and an exact outcome onset. A general Grundy onset formula is not claimed.<br>一个特定无限族满足 p = a + c，并给出胜负序列的最早起点。未给出 Grundy 起点的通式。 |

<details>
<summary>Study notes and verification · 研究说明与核验范围</summary>

## [An exact single-hit family of three-move subtraction games](SingleHit/README.md)

最小最终周期只整除一个两步和的三步减法博弈无限族及其最早胜负起点

For integers h,k ≥ 2 set W = 6h + 5, a = kW + 2, b = 2a + 4 and c = b + W. In the ordinary game with moves a,b,c starting at heap zero, the common least eventual period of outcomes and Grundy values is H = a + c. Of the three pair sums only H is divisible by that period. The earliest onset for outcomes is ((h + 1)k + 6)H − (W − 13). We do not give a general formula for the Grundy onset or settle all single-hit cases. A period-90 cyclic example does not arise from heap zero.

Research software and technical report. The verification notes specify the scope of formal proofs, finite checks and written arguments. AI systems assisted with research, drafting and review. This record makes no claim of priority or human peer review.

[Report and source](SingleHit/README.md) · [Previous snapshot](https://github.com/QingCaiA/ward-subtraction-wedge/tree/8d279af4c7cc23f4fa1be7ca11bec5397cff8967)

---

## [Cycle counts and two period results in a region of three-move subtraction games](PeriodCircuits/README.md)

三步减法博弈一个参数区域内的闭路计数和两项周期结果

In the region specified in the report, normal-play one-heap subtraction games with moves a < b < c have a common least eventual outcome and Grundy period p. We count cycles in the case where p divides exactly one of a+b, a+c and b+c. In a first subregion we give explicit periods and starting indices. A second result concerns even integers W ≥ 8 and integers k ≥ 2 with a = (k+1)W−5, b = 2a+3 and c = b+W. For this family and its positive integer dilations, p is the gcd of the pair sums divisible by p. This identity presupposes the set of divisible sums. Lean verifies both results. The single-sum case throughout the region remains open.

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

[Report and source](PeriodCircuits/README.md) · [Previous snapshot](https://github.com/QingCaiA/ward-subtraction-wedge/tree/b44c77ec62c41b460cf0acc793a4273974885747)

---

## [Pair-sum divisibility and period bounds for a family of three-move subtraction games](PairSums/README.md)

一族三种步长减法博弈的两两和整除与周期界

In normal play on one heap, take the three positive integer moves a < b < c. Write x = b − 2a, W = c − b and b − a = kW + r with integers k ≥ 2 and r satisfying 0 < 2x < W and x < r < W. The outcome and Sprague–Grundy sequences are known to have the same least eventual period p. If p divides at least two of a + b, a + c and b + c, it equals the greatest common divisor of those sums it divides. If it divides just one sum S, put m = S/p. We prove 2m² gcd(a, b, c) < S. Whether p always equals S in the single-sum case remains open here.

This software supplement contains Lean 4.36.0 sources, Chinese mathematical notes and verification records. Formal checks cover the stated Lean declarations and use precompiled dependencies. QingCaiA directed the research. OpenAI Codex contributed proofs, software and documentation. Gemini Helium reviewed the draft release wording. This release makes no claim of priority or of independent human peer review.

[数学报告](PairSums/研究结论.md) · [Verification](PairSums/复现.md) · [Previous snapshot](https://github.com/QingCaiA/ward-subtraction-wedge/tree/ddfeb2f924d2a82ee2e37508e536e0cb7c717ee0)

</details>

## Base results

**Sharp preperiod records in three-move subtraction games**

**Literature update · 24 December 2026.** [Low, Theorem 1.1](https://arxiv.org/abs/2612.36820v1), subsequently proved eventual outcome and Grundy period equality for all ordinary three-move games. The present result gives the common value a + c on the stated region, computes both preperiods and identifies the extremizing triples. The separate family in [Jo's note](https://doi.org/10.5281/zenodo.25294953) satisfies b > 3a.

[中文论文与证明](PAPER.zh.md) · [Proof index](THEOREMS.md) · [查新报告 / prior work](PRIORITY.md) · [Lean transcript](verification.txt)

For a family of two-dimensional regions in the normalized move space we determine the **whole Sprague–Grundy word**, both exact preperiods, and the **maximizers at every cutoff** on the largest move. A length-$c$ window suffices to certify outcome repetition. Even at the correct period, a length-$(c-1)$ match can fail on the very next heap.

## The family

Play normal subtraction on one heap with exactly three positive moves $a<b<c$. Overshooting is forbidden. Number heaps from zero. Put

$$
x=b-2a,\quad W=c-b,\quad y=W-x,\quad P=b-a=kW+r,\quad 0\le r<W.
$$

We require **$0<x<y$, $k\ge2$ and $r\le x$**. No coprimality is assumed. These triples satisfy $2a<b<c<3a$. For any fixed $k$, the three freely variable integer weights are $y-x,x-r,r$ with the first positive and the last two nonnegative and not both zero. See [`cone` and `weights`](Families.lean). The earlier [line $y=x$](https://github.com/QingCaiA/ward-subtraction-transients/tree/228a69ba4268e95e60ddf1ecb93e5c8a72153f03) lies outside the family.

## Exact period and first repeats

The least eventual period of both sequences is $H=a+c$. Among the three pair sums it divides only $a+c$, verifying [Ward's Case II](https://arxiv.org/pdf/1606.04029#page=2) here. Write $q_G$ for the earliest repeating heap of the SG values and $q_O$ for the corresponding onset of the losing positions.

| Condition | $q_G$ | $q_O$ | $q_G-q_O$ |
|---|---:|---:|---:|
| $r=0$ | $(k-1)H+W$ | $(k-1)H+W-a$ | $a$ |
| $r>0$ | $kH+b+r$ | $kH-P+x+r$ | $a+b$ |

For either sequence a shift $d>0$ works from $s$ exactly when $H\mid d$ and $s\ge q$. This is also the exact criterion for two equal length-$c$ windows at $s,s+d$. Thus the first repeated state is fully observed after $T=q+H+c$ terms. [`classification`](Results.lean) takes the original moves as input. [`tight_window`](Short.lean) proves optimality of the outcome window for every game with $r=1$.

## Sharp bounds and records

Throughout the family $0<q_O<q_G<bc$, including the outcome bound in [Flammenkamp's Conjecture 6](https://wwwhomes.uni-bielefeld.de/achim/diss.ps.gz), printed p. 6. In fact

$$
12q_G+4c+8\le3c^2,\qquad 12q_O+22c\le3c^2+52.
$$

In either inequality equality holds exactly for $(3k,6k+1,6k+4)$, $k\ge2$. The leading coefficient $1/4$ is optimal even for primitive triples in either remainder branch. [`sharp_envelope` and `sharp_zero`](Envelope.lean) include the corresponding bounds for $T_G,T_O$.

**For any integer cutoff $N\ge14$ except 21**, put $K=\lfloor(N-2)/6\rfloor$ and take $R=0$ if $N\le6K+3$, otherwise $R=1$. Among games in the family with $c\le N$, the unique maximizer of each of $q_G,q_O,T_G,T_O$ is

$$
(3K+R-1,\ 6K+2R-1,\ 6K+2R+2).
$$

There are no games below 14. At $N=21$ the game $(8,17,21)$ gives $(76,51,126,101)$. Only the outcome onset ties, with $(8,17,20)$ giving $(59,51,107,99)$. See [`records` and `records21`](Records.lean). These are **regional** records. The unrestricted problem for three moves remains outside the proof.

## Verification and credit

Use [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) with `lean` and `leanchecker` on PATH and Python 3.9+. The proof imports only Lean's bundled libraries. Run in this directory.

```sh
python verify.py
python experiment.py
```

The first command compiles the sources in an empty temporary directory, lists public types and transitive axiom dependencies and replays `Families` with all imports in a fresh kernel. The optional second command independently computes both sequences and finds the first repeated states for the [finite check](experiment.txt). No computation from Python is used in the proof.

Research and release directed by QingCaiA with substantial assistance from OpenAI Codex. No peer review, worldwide priority or first formalization is claimed. See [scope and search limits](PRIORITY.md). [Code MIT, article and documentation CC BY 4.0](NOTICE.md).
