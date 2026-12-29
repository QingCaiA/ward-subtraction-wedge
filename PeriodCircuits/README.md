# Cycle counts and two period results in a region of three-move subtraction games

三步减法博弈一个参数区域内的闭路计数和两项周期结果

In the region specified in the report, normal-play one-heap subtraction games with moves a < b < c have a common least eventual outcome and Grundy period p. We count cycles in the case where p divides exactly one of a+b, a+c and b+c. In a first subregion we give explicit periods and starting indices. A second result concerns even integers W ≥ 8 and integers k ≥ 2 with a = (k+1)W−5, b = 2a+3 and c = b+W. For this family and its positive integer dilations, p is the gcd of the pair sums divisible by p. This identity presupposes the set of divisible sums. Lean verifies both results. The single-sum case throughout the region remains open.

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

QingCaiA · [Previous archive](https://zenodo.org/records/25711337)

## Reading guide

TwoDivisions gives closed periods and starting indices. Circuits gives an identity conditional on the set of divisible sums and addresses the single-sum case in a subfamily. Set R41_LEAN to the Lean 4.36.0 executable. The historical driver fingerprint in the Circuits receipt describes the original environment. The portable driver uses public-driver.sha256.

### 两次带余除法区域

[Report](TwoDivisions/研究结论.md) · [Lean](TwoDivisions/Lean/HalfTable.lean) · [Verification or companion evidence](TwoDivisions/复验.md)

From `TwoDivisions/` with Python 3.11 or later and Node.js run the following finite or archived-evidence checks.

~~~text
python -B -X utf8 audit.py
python -B -X utf8 test_formula.py
node check.cjs ../Circuits/reference
~~~

### 闭路计数与偶宽族

[Report](Circuits/研究结论.md) · [Lean](Circuits/Lean/CycleMain.lean) · [Verification or companion evidence](Circuits/复验.md)

From `Circuits/` with Python 3.11 or later run the following finite or archived-evidence checks.

~~~text
python -B -X utf8 check_samples.py
~~~

## Scope and reuse

This archive contains the new module or modules of the series. The links above point to the relevant verification instructions and inherited inputs. Archived Lean checks refer to the supplied formal statements and their assumptions. Rechecking the archive does not rerun every Lean build. Where used, LEAN_BIN denotes the selected distribution’s bin directory and LEAN_PACKAGES the directory of prebuilt Lake packages. Paths in the verification guides have been made portable. The original Lean files are unchanged.

Earlier and third-party materials retain their notices. See the associated Zenodo record for licensing.
