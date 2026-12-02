REPORT:

**No counterexample occurs in either mixed-swap sector.** For \(S_7\) with three sets and row highest weight \((3,2,2)\), every classical harmonic in the two tested sectors lifts to formal \(q\).

| Signs under \((12),(34),(56)\) | Lowering matrix | Classical rank | Formal rank | Harmonic dimension, classical and formal |
|---|---:|---:|---:|---:|
| \((-,+,+)\) | \(4281\times112\) | 89 | 89 | 23 |
| \((-,-,+)\) | \(2591\times92\) | 67 | 67 | 25 |

I projected the 840 semistandard tableau products and applied the column-total rescaling to solve the first-order equations. After conjugation and multiplication by \((1+q)(1+2q)\), the remaining equations form a pencil \(A+qE\). The ordinary quadratic derivative carries multiplier \(1+2q\) on a column of total 2 and \(1+q\) on a column of total 3; the cubic multiplier is 1. Higher derivatives vanish.

**Exact lift certificate.** In sector order, the classical pivot minors were \(48666\) and \(35364\) modulo \(65537\), and rational kernel calculations gave \(K=\ker A\) of dimensions 23 and 25. For pivot rows \(R\) and columns \(J\), set \(T_{J,:}=A_{R,J}^{-1}E_{R,:}\), with other rows zero. Exact arithmetic verified that \(U=K+TK\) has dimensions 41 and 43, respectively, and that in both sectors \(TU\subseteq U\) and \((E-AT)U=0\). Thus every \(v\in K\) has the formal lift
\[
(A+qE)(I+qT)^{-1}v=Av=0,
\]
which specializes to \(v\) at zero in the conjugated coordinates.

In both sectors \(E|_K\) has rank 18: keeping classical coordinates unchanged fails in 18 independent directions, but **no harmonic dimension is lost**. This rules out the proposed counterexample in these sectors, not elsewhere in Conjecture 1.1.
