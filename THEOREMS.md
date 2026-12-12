# Theorem and verification index

[Article in Chinese](PAPER.zh.md) · [Public types and transitive axioms](verification.txt)

The root module is [Families.lean](Families.lean). In the table, `P.` abbreviates `Wedge.Param.` and `W.` abbreviates `Wedge.`. The displayed types in the transcript expand these names. All variables representing moves, offsets, lengths, multipliers, remainders or cutoffs range over naturals. A preperiod counts heaps before repetition, starting at heap zero. A prefix of length $M$ includes heaps $0$ through $M-1$.

| Article claim | Lean entry | What it checks |
|---|---|---|
| Section 1, game | [`W.nim`, `W.reachable`, `W.normalSG`, `W.losing`](Game.lean) | Ordinary recursive mex, exact exclusion and coverage for the three legal options, losing-position recurrence. |
| Section 1, coordinates | [`W.Param`](Data.lean), [`P.geometry`](Game.lean), [`W.region`, `W.encode`, `W.recovered`, `P.input`](Results.lean) | Both input directions, ordering and recovery of quotient and remainder. |
| Section 1, range at each quotient | [`W.coordinates`, `W.cone`, `P.weights`](Families.lean) | Free integer weights and recovery of every admissible parameter record. |
| Theorem 1, original inputs | [`W.classification`](Results.lean) | From moves alone, full word, strict product bound, both period tests and both least observed lengths. |
| Theorem 1, arithmetic | [`P.ward`, `P.lag`](Results.lean), [`P.bounds`](Envelope.lean) | Only $a+c$ selected, gcd with zero for each omitted sum, lag and strict inequalities. |
| Section 3, full word | [`P.formula`](Formula.lean) | Function equality between `W.nim` and [`P.word`](Rows.lean) on all heaps. |
| Section 4, least period | [`P.primitive`](Primitive.lean), [`P.grundy`, `P.outcome`](Onsets.lean) | Unique cyclic marker and last mismatches. |
| Theorem 1, exact shifts | [`P.cycleG`, `P.cycleO`](Windows.lean) | Every positive shift and every start, applied to the actual recursive game. |
| Theorem 2, finite criterion | [`W.propagate`, `W.full_shift`, `W.loss_shift`, `P.windowG`, `P.windowO`, `P.first_pair`](Windows.lean) | A full window forces future equality. `W.seen` quantifies over all pairs of starts. |
| Theorem 2, failure of short windows | [`P.two_strips`, `P.false_echo`, `P.tight_window`](Short.lean) | Exact disagreement set in block $k-1$, false match of length $c-r$, and an iff for sufficient outcome length when $r=1$. |
| Theorem 3 | [`P.Sharp`, `P.sharp_envelope`, `P.sharp_zero`, `P.attainment`, `P.quadratic_optimal`](Envelope.lean) | Eight inequalities with necessary and sufficient equality conditions, primitive witnesses beyond every size, lower bound quantified over rational coefficients. |
| Theorem 4 | [`P.Below`, `P.min_cutoff`, `P.records`, `P.records21`, `P.record_step`](Records.lean), [`P.extrema`](Families.lean) | Strict simultaneous comparison, special tie at 21, record transitions and explicit polynomials. |

## Local proof of the word

[Rows.lean](Rows.lean) defines three column predicates and the block types. [Residues.lean](Residues.lean) handles the changing moduli by proving the relevant offset identities. Each file below gives three theorems, ending in `A`, `B`, `C`, respectively. Each checks all of the corresponding column ranges in the option table of the article.

| Transition | Proofs |
|---|---|
| No earlier block to $D_0$ | [`firstA` through `firstC`](First.lean) |
| $D_m$ to $D_{m+W}$ | [`movingA` through `movingC`](Moving.lean) |
| $D_{L-2W}$ to block $k-1$ | [`contactA` through `contactC`](Contact.lean) |
| Block $k-1$ to block $k$ | [`burstA` through `burstC`](Burst.lean) |
| Block $k$ to the stable block | [`restA` through `restC`](Rest.lean) |
| Stable block to itself | [`repeatA` through `repeatC`](Repeat.lean) |

[`P.local_mex`](Transfer.lean) maps the ten column ranges to increasing indices. [`P.transitions`, `P.read_word` and `P.fetch_word`](Formula.lean) connect the adjacent blocks, including absent moves at the start. [`P.solve`](Game.lean) uses strong induction and mex uniqueness.

## Rechecking

The pinned toolchain is [Lean 4.36.0](lean-toolchain), commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The only external import is `Std` from that distribution. No Mathlib, previous project checkout, compiled dependency cache or network access is needed after installing Lean and Python. Run `python verify.py` with the pinned executables on PATH. Use `--record` to regenerate the transcript after success. The original run used Python 3.12.14.

[The verifier](verify.py) copies just the toolchain pin and the listed source modules into a fresh directory, normalizes CRLF to LF, hashes each source, checks imports, compiles serially with warnings promoted to errors and generates `#check` and `#print axioms` for the named public declarations. It checks the exact correspondence between inventory and axiom reports. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. The final step is `leanchecker --fresh --verbose Families`, which replays the imported constants into a new kernel environment. The [transcript](verification.txt) contains 20 modules, 68 public theorems, 52 definitions and 2 structures. Private auxiliaries are part of kernel replay and of the transitive dependencies where used. Source screening only supplements these checks.

[The independent experiment](experiment.py) can be run with `python experiment.py --limit 128`. It enumerates triples in move coordinates, calculates both mex and binary outcomes directly, and records the first duplicate length-$c$ state separately for each. It checks the onset formulas, the two strips, and the sets of maximizers for all four quantities at every cutoff. See [output](experiment.txt). The Lean development makes no reference to the experiment.
