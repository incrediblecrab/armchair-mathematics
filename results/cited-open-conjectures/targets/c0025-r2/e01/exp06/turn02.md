REPORT:

**Neither proposed alternating-group action gives a counterexample.** The supplied \(k\)-subset bound is \(1/3>89/325\). For \(A_n\) acting on unordered partitions into triples, the exact computation rules out every \(n=3m\ge6\). At \(n=3\) the induced permutation group is trivial, hence not simple.

| \(n\) | Derangements in \(A_n\) | Exact \(\delta\) |
|---:|---:|---:|
| 6 | \(144/360\) | \(2/5\) |
| 9 | \(73548/181440\) | \(227/560\) |
| 12 | \(161695764/239500800\) | \(499061/739200\) |

To reproduce these counts, a permutation fixes a triple partition exactly when its cycle lengths can be grouped into pieces of the forms \((r,r,r)\), \((r,2r)\), or \((3r)\). These are the three possible cycle patterns on an orbit of \(r\) triples, according to how the permutation acts on one triple after \(r\) steps. Summing \(n!/\prod_j j^{c_j}c_j!\) over even cycle types that fail this test gives the table, where \(c_j\) counts the \(j\)-cycles. At \(n=12\), the disjoint events of containing a 7-cycle or an 11-cycle already give \(1/7+2/11=25/77>89/325\).

**For every \(n=3m\ge15\), \(\delta\ge807/2560>89/325\).** A permutation with exactly one or two fixed letters and no 2-cycle cannot fix a triple partition: the triple containing a fixed letter would be invariant, so its other two letters would have to be both fixed or transposed.

After prescribing \(t=1\) or \(2\) fixed letters, the remainder is uniform in \(A_{n-t}\). In inclusion–exclusion for avoiding all 1- and 2-cycles there, prescribing at most five cycles leaves at least three letters free, so exactly half the completions have the required parity. Thus the order-\(i\) intersection sum is \(\sum_{a+b=i}1/(a!\,2^b b!)=(3/2)^i/i!\) for \(i\le5\). Fifth-order Bonferroni gives avoidance probability at least \(269/1280\). Summing over choices of the exact fixed set contributes weights \(1\) and \(1/2\), giving \((1+1/2)(269/1280)=807/2560\).

This excludes both proposed families without extrapolation; it does not settle Question 2.24 for other actions.
