REPORT:

**No counterexample exists in the tested three-block class.** I exhaustively checked 352 antichain profiles for \(m=4\), 2,431 for \(m=5\), and 21,760 for \(m=6\), without restricting ranks. For every tested \((m,d)\), the maximum size at VC-dimension at most \(d\) was exactly \(\binom{3m}{d}\). Only the complete layers of ranks \(d\) and \(3m-d\) attained it.

| \(m\) | \(d\) | \(\binom{3m}{d}\) | Profiles above bound | Largest admissible mixed-rank family | Shattered shapes covering all above-bound profiles |
|---:|---:|---:|---:|---:|:---|
| 4 | 4 | 495 | 88 | 420 | \((1,2,2)\) |
| 4 | 5 | 792 | 15 | 771 | \((1,2,3)\) |
| 5 | 5 | 3,003 | 922 | 2,880 | \((1,2,3)\) |
| 5 | 6 | 5,005 | 72 | 4,978 | \((1,3,3)\) |
| 6 | 6 | 18,564 | 10,012 | 18,381 | \((2,2,3)\) or \((1,3,3)\) |
| 6 | 7 | 31,824 | 2,478 | 31,791 | \((2,3,3)\) |
| 6 | 8 | 43,758 | 120 | 43,596 | \((2,3,4)\) |

The trace test used **ordered** trace counts \(t\), even though the block counts \(s\) of the tested set were sorted. For each \(s\) with \(\sum_i s_i=d+1\), shattering required that every \(0\le t\le s\) have a selected triple permutation \(v\) satisfying \(t_i\le v_i\le t_i+m-s_i\) in all three blocks. This is exact: the remaining \(v_i-t_i\) elements must be chosen outside the tested set in block \(i\).

In six of seven cases, a single shape certifies that **every** above-bound profile violates the VC constraint. At \((m,d)=(6,6)\), no single shape suffices: 9,752 profiles shatter shape \((2,2,3)\), 9,716 shatter shape \((1,3,3)\), and their union covers all 10,012. The proposed search is therefore exhausted at these parameters; it supports, but does not settle, the unrestricted conjecture.
