REPORT:
**No counterexample occurs among the 7,770 proposed pairs.** Every pair differed at \(t=1\), where all nine slots contain their actual branches. Every pair also differed at the cubic term, the first perturbation coefficient not forced to agree by the slot counts.

The search used all unordered triples of distinct rooted tree types of orders 1–6, with \(1,1,2,4,9,20\) types by order. For each triple, let \(\Delta(t)\) be the value for \(AAB\mid BBC\mid CCA\) minus that for \(AAC\mid BBA\mid CCB\), using baseline \(G_0=1\). At \(q=1/2\) modulo \(p=167772161\), the exact results were:

| Quantity | Ties | Product of squared differences modulo \(p\) |
|---|---:|---:|
| Actual trees, \(\Delta(1)\) | 0 | 88154860 |
| Cubic coefficient, \([t^3]\Delta(t)\) | 0 | 160103869 |

The computation used the stable rooted recurrence \(P_T(z)=z\prod_U(F(U)-P_U(z))\), with \(F(T)=L(P_T)\) and \(L(z^k)=(1-q^k)^{-1}\). This sums over every nonnegative root color, without a color cutoff. All denominators through \(k=58\) were invertible modulo \(p\), so the nonzero product at \(t=1\) certifies that **every pair has unequal stable specializations**, not merely unequal approximations.

For the 49-vertex control with \(A,B,C=P_5\) rooted at its endpoint, neighbor, and middle, respectively, the two \(t=1\) residues were \(139432299\) and \(149560542\). The redistribution hypothesis is ruled out for branches through order six; Conjecture 2.11 remains unresolved in general.
