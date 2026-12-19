REPORT:
**No counterexample occurs in the specified family.** Across both sizes, all 8,336,620 mask-pair/target choices had deficit exactly zero or one.

| \(n\) | Unordered mask pairs | Both masks even-weight: passed rows 0 and 2 | Of those, passed row 1 | Other pair/target choices | Of those, passed row 0 |
|---:|---:|---:|---:|---:|---:|
| 32,767 | 801,115 | 1,936,116 | 0 | 1,268,344 | 0 |
| 65,535 | 1,283,040 | 3,204,460 | 0 | 1,927,700 | 0 |

For two even-weight masks, reflection \(k\mapsto n-k\) cancels centered rows 0 and 2 **over the integers**. Every such target had a nonzero centered first moment modulo \(1{,}000{,}000{,}007\). Since that moment is \(n m_0-2m_1=-2m_1\), Lemma 3.1 gives deficit exactly one. Every other target had \(m_0\ne0\) modulo the same prime, giving deficit exactly zero.

No four-row modular survivor required integer verification. This rules out the hypothesis at both requested sizes; it does not settle the conjecture for unrestricted profiles.
