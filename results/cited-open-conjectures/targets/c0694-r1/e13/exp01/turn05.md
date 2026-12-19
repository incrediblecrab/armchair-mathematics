REPORT:
**The \(n=64\) rational LP is feasible.** An explicit weight vector satisfies the Fourier, cycle-type, and integer coset-occupancy constraints. The proposed obstruction therefore cannot rule out a complement at \(n=64\). This is a certificate for the relaxation, not a tiling or a counterexample to the conjecture.

Give the trivial and sign representations weight \(1/4032\) each. Use the following three additional weights, splitting each equally between the displayed shape and its transpose when they differ. Set every other weight to zero.

| Shape \(\lambda\) | Total weight on its transpose orbit |
|---|---:|
| \((13,11,8,6,6,5,4,3,3,2,1,1,1)\) | \(1514831/1605632\) |
| \((14,11,8,6,5,4,4,3,3,2,1,1,1,1)\) | \(808277/14450688\) |
| \((8^8)\) | \(1/8192\) |

**Cycle-type check.** All three shapes have content sum zero. The weights are positive and sum to one, so \(f(1)=1\) and \(f\le1\). Transpose pairing gives \(f=0\) on all 870,677 odd types. On 870,947 even types, the column-orthogonality bound \(\lvert\chi_\lambda(g)\rvert\le\lfloor\sqrt{|C_{S_{64}}(g)|}\rfloor\) certified \(f(g)\ge1/8192\). Exact Murnaghan–Nakayama evaluation on the six remaining types gave \(f(3)=f(2,2)=0\); apart from the identity, the other three also exceeded \(1/8192\). This covers all 1,741,630 cycle types.

**Occupancy check.** For a Young subgroup \(H_\alpha\) containing an odd permutation, put \(b=|H_\alpha|\), \(q=4032\), and \(u=b\bmod q\). After removing the trivial contribution, the required inequality is exactly
\[
q b^2\sum_{\lambda\ne\mathrm{triv},\mathrm{sgn}}
w_\lambda\,\frac{K_{\lambda,\alpha}}{\chi_\lambda(1)}
\;\ge\;u(q-u).
\]
Integral means pass by nonnegativity. For \(b\le q\), the original inequality follows from \(\sum_{h\in H}f(h)\ge f(1)=1\).

There were **26,141** remaining subgroup types. Every one has largest block at most seven, so \((8^8)\) dominates its block partition and \(K_{(8^8),\alpha}\ge1\). That unit bound alone certified 5,423 rows; exact square-shape Kostka numbers, computed by horizontal-strip addition, certified another 20,243. The remaining 475 all had \(b\le24,883,200\). On **every** deficient row with \(4032<b\le24,883,200\), the first transpose orbit alone sufficed: summing its character over even elements of \(H\), exactly through support 12 and with the column-orthogonality lower bound thereafter, gave a certified left-to-right ratio of at least \(12305371287666428479/2416901768461221888>5\). No occupancy row failed.
