REPORT:

**No counterexample in this family.** Of the 1,840 rooted caps of orders 4–11 with root degree at least two, exactly two unordered pairs shared a physical bound-state energy and had different response derivatives there. All 42 finite joins of orders 26–46 lost to the best same-order balanced double comet. For both pairs, the ratio of the join gap to the best comet gap was smallest at \(n=26\) and increased strictly at every subsequent order.

The factor search found 1,770 distinct physical energies, 69 shared by multiple caps. The two derivative-mismatched pairs are below. Each parent list gives the parent of vertices \(1,2,\ldots\) in order; vertex \(0\) is the port. The common energy is \(x=\sqrt t+1/\sqrt t\), with \(t\) the unique root of the given factor in the indicated interval.

| Pair | Parent lists | Irreducible factor and isolating interval |
|---|---|---|
| A | `[0,0,2,3,3,5,5,5,5]`; `[0,0,0,3,3,5,6,6,6,6]` | \(t^4-2t^3-t^2-3t+1\), \((16/55,7/24)\) |
| B | `[0,0,2,2,4,5,5,7,7,7]`; `[0,0,2,3,4,5,4,7,4,9]` | \(t^4-t^3-2t^2-2t+1\), \((5/14,34/95)\) |

**Closest comparisons.** With \(D=2^{64}\), exact shifted-tree inertia gave these strict gap intervals at \(n=26\). Here \(L\) counts edges between ports.

| Tree | Lower bound on \(Dg\) | Upper bound on \(Dg\) |
|---|---:|---:|
| \(C(5,16)\) | 791648428867208 | 791648428867212 |
| Pair A, \(L=6\) | 80651615368755140 | 80651615368755144 |
| Pair B, \(L=5\) | 175068341647579520 | 175068341647579524 |

For every finite join and every legal comet parameter, the path recurrence and exact inertia bracketed \(\lambda_1,\lambda_2\) separately, with counts strictly above their respective bracket endpoints of \((1,0)\) and \((2,1)\). Even at their closest, A and B had gaps more than \(101.878\) and \(221.144\) times the comet gap, respectively. Exact resonance with unequal derivatives therefore **does occur**, but it yields no counterexample in the tested range; the unrestricted conjecture is not decided by this computation.
