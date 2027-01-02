# Exact onsets and two families in three-move subtraction games

This supplement extends the [earlier release](https://doi.org/10.5281/zenodo.25795642) at [commit 93eaea9f0b94](https://github.com/QingCaiA/ward-subtraction-wedge/tree/93eaea9f0b9456435555eea0a53b19bca136579d). It uses the region of [PairSums](https://github.com/QingCaiA/ward-subtraction-wedge/tree/93eaea9f0b9456435555eea0a53b19bca136579d/PairSums). All 186 supporting modules in this proof were already public in [SingleHit/Origins/support](https://github.com/QingCaiA/ward-subtraction-wedge/tree/93eaea9f0b9456435555eea0a53b19bca136579d/SingleHit/Origins/support).

## Setting

In normal play on one heap, the positive subtraction moves are $a<b<c$. The game starts with the ordinary rule at zero. Write $G(i)$ for its Grundy value and call $i$ losing when $G(i)=0$. Define

$$
x=b-2a,\qquad W=c-b,\qquad b-a=kW+r,\quad 0\le r<W.
$$

Throughout the [main region](Input.lean), $0<2x<W$, $k\ge2$ and $x<r<W$. These inequalities imply $c\le a+b$. The [exact periodicity predicate](Masks.lean) uses the common least eventual period $p>0$ and the earliest starting indices $q$ for outcomes and $Q$ for Grundy values. For any starting index $s$ and positive shift $d$, the sequence repeats from $s$ with shift $d$ exactly when $p$ divides $d$ and $s$ is at least its own starting index. This determines the triple uniquely. Two proposed least periods would divide one another by taking a common late start, and then each onset would be the first valid start for that period.

## What has been added

**1. Two maximum formulas.** [Wedge.Onsets.maxima](Maxima.lean) proves that $q>0$ and $q-1$ is the largest $i$ for which $i,i+a,i+b,i+c$ are all winning. Put $A=q+a$ and $B=q+b$. A mismatch means $G(i+p)\ne G(i)$. Then $Q$ is the largest of the following candidates.

* $A$ itself
* $i+1$ for a mismatch in $[A,B)$
* $i+(t-1)a+1$ for a mismatch in $[B,B+a)$, where $t$ is the first positive integer for which $i+ta$ is losing

The last clause of **maxima** applies to mismatches in $[B,B+a)$. There $t$ exists and $t+2\le p/\gcd(a,p)$. The [classification](Classification.lean) and [gate criterion](Gate.lean) give the earliest valid start. The bound uses [mismatchHigh](Spread.lean), [widthReturn](Return.lean) and [firstHit](Orbit.lean). This formula needs the period and finite mismatch data. It gives no closed expression for $Q$ solely in terms of the moves.

**2. A family with unbounded arithmetic parameters.** For every odd $N\ge5$ there are arbitrarily large integers $k\ge3$ such that

$$
W=5N+2,\qquad a=kW+N,\qquad b=2a+2N+2,\qquad c=b+W
$$

give $p$ equal to the greatest common divisor of the pair sums among $a+b,a+c,b+c$ divisible by $p$. For the same choice of $k$, this holds after multiplying all three moves by any positive integer $s$. [WideArithmetic.lean](WideArithmetic.lean) constructs admissible $k$. [Wedge.Wide.unbounded](WideFamily.lean) establishes the family and all its dilations. The sufficient condition on $k$ excludes prime divisors at most $N-2$ of $4Wk+13N+6$.

The two parameters in [BranchStrip.lean](BranchStrip.lean) are $Y=W-2x$ and $D=\min(x,r-x,Y,W-r)$. For the scaled moves they both equal $s(N-2)$, with move gcd $s$. At scale one this gives odd values at least three. Even with all dilations it excludes powers of two, including one. There is no unboundedness claim here for the separate quantity $p/\gcd(a,p)$ in the onset formula.

**3. A family with move gap $c-b=9$.** [Wedge.Joined.family](NineFamily.lean) proves the same gcd identity for every $k\ge2$ and moves

$$
(a,b,c)=(9k+1,18k+4,18k+13).
$$

Here $x=2$, $r=3$, $Y=5$, $D=1$ and the move gcd is one. If only $a+c$ is divisible by $p$ and the quotient $m=(a+c)/p$ exceeds one, [Half.joint](WardHalf.lean) gives $2m\le6$. This supplies the hypothesis $m\le3$ of [PrefixCost.nineSize](PrefixCost.lean), which rules out a proper quotient. The [branch bounds](BranchStrip.lean) handle the other two single hits. The theorem is stated for the displayed moves, without a dilation parameter.

In both families the case of at least two divisible sums uses [multipleGcd](DoubleHit.lean). For the family parameterized by $N$, [WardStrip.lean](WardStrip.lean) also handles both single hits involving $a$, and [byPrime](PrimeStrip.lean) handles the remaining sum. Separately, [Wedge.Joined.combine](NineFamily.lean) pairs the [arithmetic obstruction](WardWheel.lean) with the [prefix test](PrefixCost.lean) at every prefix for each prime dividing $S/p$ when just one pair sum $S$ is divisible by $p$. This is a necessary condition, independent of the proof for the move gap nine.

For either family, if just one pair sum is divisible by $p$, then it equals $p$. The gcd identity uses the set of sums divisible by $p$ and does not itself identify that set. The general single-hit problem remains open. These results do not settle the unrestricted three-move conjecture.

## Reproduction

Use Python 3.10 or later and the official Lean 4.36.0 distribution including **leanchecker**. The mathematical files import only this distribution's standard library and local sources. From this directory run

~~~sh
python -B -X utf8 verify.py
~~~

If the tools are outside your search path, use the explicit directory option.

~~~sh
python -B -X utf8 verify.py --bin /path/to/lean-4.36.0/bin
~~~

[verify.py](verify.py) compiles the 191 modules imported by or including [Milestones.lean](Milestones.lean) in a temporary directory, one at a time. This comprises 186 inherited modules, four added mathematical modules and one import file. It prints the four theorem signatures and axiom dependencies, replays the local declarations with [Replay.lean](Replay.lean) over the precompiled standard library and runs the official fresh check. Expected final line is **PASS leanchecker --fresh**.

The package contains source code only. The release check reused compiled objects for the 186 inherited modules after checking source and object hashes, allowing only line-ending and byte-order-mark normalization in the distributed text. It rebuilt the four added modules and import file, replayed 6,619 entries covering 6,593 distinct declarations, and passed the official fresh check. The public verifier rebuilds every local source. Replay uses the same Lean kernel and excludes the standard library itself. The allowed axioms are **propext**, **Classical.choice** and **Quot.sound**. The mathematics and software are AI-assisted and have not undergone independent human peer review.

Code is covered by the accompanying [MIT license](LICENSE). Documentation follows the [earlier attribution and licensing notice](https://github.com/QingCaiA/ward-subtraction-wedge/blob/93eaea9f0b9456435555eea0a53b19bca136579d/NOTICE.md).

## Release information

[Previous version](https://doi.org/10.5281/zenodo.25795642) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Existing code licence notices remain in effect. AI systems assisted the research, writing and verification. The checks cover the identified statements. No claim of human peer review or priority is made.
