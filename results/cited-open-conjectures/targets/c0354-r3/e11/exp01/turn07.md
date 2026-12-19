REPORT:

No counterexample exists at slack \(H=12\). The exact computation certified that every boundary-free family has cardinality at most the best product \(P\), for every positive \(p,q\). The even-slack containment lemma handles families with a boundary profile, so \(2^n w(n,p,q)=P\) whenever \(n=p+q+12\). This does not settle the conjecture at other slacks.

By complement symmetry, it sufficed to check \(p\le q\). The large-parameter weight bound excluded \(q\ge3000\). Of the **4,498,500** smaller parameter pairs, **7,667** survived the raw interior-weight test and **3,200** survived equation (1.1) and the fixed-exterior section bounds. The largest remaining \(q\) was 98. I independently replayed the lower-slack product bounds needed for the section cuts: all 4,950 pairs \(2\le p\le q\le100\) closed at each of \(H=2,4,6,8,10\). Using those certified right-hand sides, the maximal-section cuts left **3,090** pairs; adding smaller sections left **1,310**. Every section bound used to exclude a pair was recomputed in integer arithmetic.

The conflict calculation independently covered all 3,200 surviving pairs. The diagonal prefix test admitted **14,191 profiles**. Merging profiles with identical conflict neighborhoods gave **9,521 classes** and **8,719,586 conflict edges**. Each certificate repeatedly charged a clique of pairwise conflicting classes the minimum of their remaining weights, then subtracted that charge from each class in the clique. A compatible family can use at most one class per clique, so the total charge is an exact integer upper bound. Reusing these covers across parameter pairs left **78**, all with \(q<20\). Direct covers in increasing conflict-degree order closed **all 171** pairs \(2\le p\le q<20\). No branching was needed.

| \((p,q)\) | Certified boundary-free upper bound | Best product \(P\) |
|---|---:|---:|
| \((2,2)\) | 8,649 | 8,649 |
| \((2,3)\) | 12,364 | 12,364 |
| \((2,4)\) | 17,467 | 17,468 |
| \((3,3)\) | 16,899 | 16,900 |
| \((4,4)\) | 30,960 | 30,976 |
| \((6,6)\) | 89,001 | 89,401 |

The first bound is sharp even without a boundary profile: on two blocks of eight, take all sets containing at least five points of the first and at most three of the second. Every pair shares at least two points in the first block and omits at least two common points in the second. Its size is \(93^2=8,649=P\), and \(a+b\le p+q=4<6\). Thus boundary-free families can **tie** the product, but none can beat it at \(H=12\).
