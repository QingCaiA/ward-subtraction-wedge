# Sharp preperiod records in three-move subtraction games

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
