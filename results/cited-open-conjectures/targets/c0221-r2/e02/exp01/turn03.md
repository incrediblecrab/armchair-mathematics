REPORT:

**No counterexample: every classical harmonic in the tested blocks lifts to formal \(q\).** For \(G(2,4)\), two rows, and column residues \((0,0,1,1)\), exact computation proves equality of classical and formal kernel dimensions in all 60 character blocks searched. This rules out the hypothesis in these bidegrees, not Conjecture 1.1 elsewhere.

Each tuple uses character order \(++,+-,-+,--\), with the first sign for swapping the two even columns. The ranks and nullities below hold over both \(\mathbb Q\) at \(q=0\) and \(\mathbb Q(q)\).

| Bidegree | Rank | Nullity |
|---|---|---|
| (4,4) | (46,34,33,22) | (2,4,5,6) |
| (5,3) | (42,32,29,20) | (2,4,5,6) |
| (6,2) | (32,22,21,13) | (2,4,5,5) |
| (7,1) | (18,13,10,6) | (2,3,4,4) |
| (5,5) | (115,98,94,75) | (1,2,2,5) |
| (6,4) | (110,88,88,70) | (1,2,2,5) |
| (7,3) | (89,74,72,55) | (1,2,2,5) |
| (8,2) | (64,48,48,35) | (1,2,2,5) |
| (9,1) | (34,27,24,16) | (1,2,2,4) |
| (6,6) | (252,219,219,186) | (0,1,1,2) |
| (7,5) | (240,211,207,178) | (0,1,1,2) |
| (8,4) | (208,179,179,150) | (0,1,1,2) |
| (9,3) | (160,138,135,113) | (0,1,1,2) |
| (10,2) | (107,88,88,69) | (0,1,1,2) |
| (11,1) | (56,46,43,33) | (0,1,1,2) |

**Exact lift check.** In signed orbit sums of divided-power monomials, lowering to a column \((u,v)\) has coefficient \(1+q(u+v)\). Stacking orders \(2,4,6,8\) gives a pencil \(A+qB\). In all 54 positive-nullity blocks, orders \(2,4\) at \(q=1,2\bmod 65537\) matched the classical rank. The formal conclusion does **not** rely on those samples.

Rational row reduction defined a linear map \(T\) by solving the pivot equations of \(ATv=-Bv\) with free coordinates zero. The computation verified the **full** identity \(ATv=-Bv\) on the smallest \(T\)-invariant subspace containing \(\ker A\); its dimension never exceeded 20. Thus every \(v_0\in\ker A\) has the rational lift \((I-qT)^{-1}v_0\), regular at \(q=0\) with value \(v_0\). Conversely, a nonzero classical rank minor remains nonzero over \(\mathbb Q(q)\). Together these give exact equality, including at the targeted quotient level \(K=5\), where all six bidegrees retain nullities \((0,1,1,2)\).
