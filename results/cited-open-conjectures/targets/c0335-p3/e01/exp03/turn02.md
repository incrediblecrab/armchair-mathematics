REPORT:

No counterexample exists in the proposed split-degree family at any of the five orders. All **25,185 nonisomorphic trees** have strictly larger distance spectral radius than the corresponding complete 5-ary tree \(C\). The closest case is \(n=46\), where the gap is at least \(0.484662\).

All interval endpoints below are exact rationals with denominator \(10^6\), written as decimals. “Survivors” counts trees not excluded by the mean row sum alone.

| \(n\) | Split trees | Survivors | Interval for \(\rho(C)\) | Interval for \(\min_T\rho(T)\) |
|---:|---:|---:|---:|---:|
| 30 | 279 | 3 | [100.867955, 100.867956] | [101.586064, 101.586066] |
| 34 | 756 | 5 | [120.101389, 120.101390] | [120.686296, 120.686298] |
| 38 | 2,100 | 3 | [138.631319, 138.631321] | [139.127568, 139.127570] |
| 42 | 5,809 | 0 | [156.682895, 156.682896] | [160.128999, 160.129001] |
| 46 | 16,241 | 10 | [180.422050, 180.422052] | [180.906714, 180.906716] |

The enumeration is exhaustive: deleting all leaves gives a tree on \(k+1\) internal vertices with two marked degree-3 targets. Conversely, each feasible marked skeleton determines its tree uniquely by attaching leaves to reach degree 3 at the marks and degree 5 elsewhere. The exact mean row sum \(2\sum_e s_e(n-s_e)/n\) excluded 25,164 trees. For the remaining 21, the minimum coordinate ratio \((Dx)_v/x_v\), with \(x=D^j\mathbf1\), exceeded the corresponding upper bound for \(C\). At \(n=42\), even the smallest mean row sum was \(157>156.682896\).

At each order, the unique split-family minimizer was the greedy breadth-first realization: assign degrees in the order \(5^{k-1},3,3,1^{3k+1}\), filling each parent's child slots before moving to the next. Thus the split hypothesis is ruled out for \(7\le k\le11\); the result favors, but does not prove, the general conjecture.
