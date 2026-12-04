REPORT:

**No counterexample.** For every \(1\le e\le1024\), the specified family fails to realize the 13-index pattern \(U\), with no upper bound imposed on \(u\). The benchmark is exactly \(Q(57;24,1)=12\): its square indices are \(0,1,2,5,7,12,15,22,26,35,40,51\).

Exact residue checks, including zero residues, confirmed that \(U\) forces \(5,7,11,13,17\mid q\). After those filters, none of 987,097 direct candidates had a square at index 11, and none of 1,734,829 large-branch defects \(h\) had a square discriminant. The large branch is exhaustive: for \(u>L=\lceil\sqrt{294e^3}\rceil\), a square at 11 gives a positive integer \(h=3\sqrt{a+11q}-B\), and \(B\ge18u^2\) gives \(h=R/(2B+h)<294e^3/u<L\).

An independent pass **without** the five forced-prime filters found exactly two progressions in the normalized family with squares at \(0,1,3,11\). In both, those were the **only** square indices among all 57 terms.

| \((e,u)\) | \(a\) | \(q\) | Roots at \(0,1,3,11\) |
|---|---:|---:|---|
| \((12,13)\) | 49,284 | 235,872 | 222, 534, 870, 1,626 |
| \((518,801)\) | 2,651,758,210,084 | 3,391,274,184,480 | 1,628,422, 2,458,258, 3,581,282, 6,321,058 |

This exhausts the proposed defect range for \(U\). It does not exclude \(U\) for \(e>1024\) or establish \(Q(57)=12\).
