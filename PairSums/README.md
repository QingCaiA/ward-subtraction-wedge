# Pair-sum divisibility and period bounds for a family of three-move subtraction games

一族三种步长减法博弈的两两和整除与周期界

In normal play on one heap, take the three positive integer moves a < b < c. Write x = b − 2a, W = c − b and b − a = kW + r with integers k ≥ 2 and r satisfying 0 < 2x < W and x < r < W. The outcome and Sprague–Grundy sequences are known to have the same least eventual period p. If p divides at least two of a + b, a + c and b + c, it equals the greatest common divisor of those sums it divides. If it divides just one sum S, put m = S/p. We prove 2m² gcd(a, b, c) < S. Whether p always equals S in the single-sum case remains open here.

This software supplement contains Lean 4.36.0 sources, Chinese mathematical notes and verification records. Formal checks cover the stated Lean declarations and use precompiled dependencies. QingCaiA directed the research. OpenAI Codex contributed proofs, software and documentation. Gemini Helium reviewed the draft release wording. This release makes no claim of priority or of independent human peer review.

See [Ward, Conjecture 1](https://arxiv.org/pdf/1606.04029#page=2) and [Low, Theorem 1.1](https://arxiv.org/pdf/2612.36820#page=2). Equality of the two least eventual periods is known for three moves. This supplement studies their value on the stated region.

[数学报告](研究结论.md) · [复现和验收](复现.md) · [Previous archive](https://zenodo.org/records/25131891)

Extract into a clean directory with file bytes preserved. The Lean sources match the checked versions. Public packaging omits private correspondence and local records. Paths, notes, checksums and offline packaging checks have been adapted for distribution. Historical module names identify earlier work. Existing notices are retained.
