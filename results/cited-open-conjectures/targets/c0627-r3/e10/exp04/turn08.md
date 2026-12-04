REPORT:

**No counterexample.** At \(q=3,\ k=7\), the doubled-sites-plus-one-singleton construction is ruled out for **every** choice of sites in ranks 6 and 7. At the conjectured thresholds of 33 and 35 terms, every triple-free sequence of this form has at least **7,910** and **3,086** indexed zero-sum subsequences of length 21, respectively. These are certified lower bounds, not claimed sharp minima.

| Explicit family | Exact minimum \(N_{21}\) over heights |
|---|---:|
| Boolean-weight seed, singleton \(11100\) | 157,896 |
| \(\mathbb F_{27}\) trace-parabola seed, any singleton placement | 476,297 |
| Four-bit cube plus a repeated fibre, both height coordinates arbitrary, any singleton placement | 43,917 |

The minima were replayed by indexed subset counting. For example, the Boolean minimum is attained by height 0 on the origin and five units, height 2 on all ten weight-two sites, and height 1 on the singleton \(11100\). Separately, all **8,436,285** choices of 17 doubled parabola sites, in 4,041 symmetry classes, already force a zero-sum 21 **before** the singleton is added: each core had a two-dimensional kernel subspace with a feasible mask in every direction, so every height functional kills one.

For the uniform bound, translate the singleton to zero. A doubled-site kernel word with \(i\) ones and \(j\) twos contributes exactly \(2^i\) indexed witnesses if \(i+2j\in\{20,21\}\), and zero otherwise. The length-marked Davenport bound forces a Boolean kernel word of weight \(t\in\{6,9,12,15\}\) when there is no zero triple. On a dimension-ten subcode containing that word, I grouped compositions inside and outside its support and bounded the indexed sum using character orthogonality. The solver supplied multipliers; the resulting inequalities were checked termwise with integer arithmetic.

| Certified lower bound on \(N_{21}\) | \(t=6\) | \(t=9\) | \(t=12\) | \(t=15\) |
|---|---:|---:|---:|---:|
| Rank 6, length 33 | 7,910 | 13,601 | 25,467 | 88,422 |
| Rank 7, length 35 | 3,086 | 9,603 | 22,508 | 88,178 |

A zero triple cannot rescue the construction. After deleting it, \(2r+18\) terms remain. Marking lengths in \(C_9\) and testing \(D(C_3^r\oplus C_9)=2r+9\) terms gives a zero sum of length 9 or 18. If it gives 9, delete those nine and repeat; either outcome supplies an 18 disjoint from the original triple. Thus this hypothesis is excluded, while Conjecture 1.1 remains unresolved for general sequences.
