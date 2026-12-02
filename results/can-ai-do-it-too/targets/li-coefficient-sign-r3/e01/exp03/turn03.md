REPORT:
**None of the 284 matched-pair lifts is CPET.** Every quotient \(Q=S(1,A,B)\) passed the exact cut-witness check, so every lift realizes every all-even type. But for each \((q,A,B)\), a single nearly uniform type is missing **regardless of the kink location**.

The table gives an exact obstruction for every lift. Set \(B=q-2-A\) and read the entry \(k\) for \(A=1,2,\ldots,\lfloor(q-2)/2\rfloor\), in order. Writing \(2q=mk+r\), the missing type is \((m^{k-r},(m+1)^r)\).

| \(q\) | Types verified per quotient | Lifts excluded | Obstructing \(k\), by increasing \(A\) |
|---:|---:|---:|---|
| 11 | 56 | 28 | 5, 4, 3, 2 |
| 13 | 101 | 45 | 6, 4, 3, 5, 2 |
| 17 | 297 | 91 | 7, 5, 4, 7, 3, 5, 2 |
| 19 | 490 | 120 | 8, 6, 5, 4, 3, 8, 12, 2 |

**Certificate.** Deleting the degree-4 hub leaves branches of orders \(1,2,2A,2B\). Every listed type has minimum part at least 3, so the hub block must contain both short branches. If its size is \(h\), the remaining blocks must split between the two long branches. Those in the \(2A\)-branch therefore have total size \(s\) satisfying
\[
2A+4-h\ \le s\le 2A.
\]
For every table entry and every choice of hub part \(h\), exact subset-sum enumeration found **no** subset of the remaining parts in this interval.

For example, \(q=19,A=7,B=10\) misses \((3^{10},4^2)\). The hub and its two short branches already use four vertices, so \(h=4\). The 14-vertex branch must then be filled exactly, but \(14\) is neither \(3i\) nor \(3i+4\) for any integer \(i\).

The proposed search is exhausted for these four orders: **no counterexample to Problem 4.6 in this family**. This does not establish Problem 4.6 in general, and the even-order experiment does not test Problem 4.9.
