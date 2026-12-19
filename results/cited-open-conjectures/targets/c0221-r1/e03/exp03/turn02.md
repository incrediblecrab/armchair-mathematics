REPORT:

**No counterexample occurs in the three proposed \(S_7\) column-sign types.** For highest weights \((a,1,1,1)\) with \(a=10,11,12\), the formal-\(q\) multiplicities are exactly \(2,1,1\), respectively, equal to the classical multiplicities.

| \(a\) | Sign orbits | \(\operatorname{rank}\delta\) | Matrix on \(\ker\delta\) | Rank over \(\mathbb Q\) at \(0\) | Rank over \(\mathbb Q(q)\) | Common nullity |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 19 | 2 | \(19\times17\) | 15 | 15 | 2 |
| 11 | 32 | 5 | \(40\times27\) | 26 | 26 | 1 |
| 12 | 54 | 9 | \(77\times45\) | 44 | 44 | 1 |

**Exact certificate.** Write the stacked pure and one-mark lowering matrix on \(\ker\delta\) as \(A+qE\), and let \(V\) be a basis matrix for \(\ker A\). The classical pivot minors \(B=A[R,J]\) had determinants \(-209664\), \(-17069875200\), and \(1706597351424000000\), giving the stated formal rank lower bounds. For the matching upper bounds, set \(T[J,:]=B^{-1}E[R,:]\), with all other rows of \(T\) zero. Exact rational arithmetic gave
\[
(E-AT)T^jV=0\qquad (0\le j<\dim\ker\delta)
\]
in all three cases. By Cayley–Hamilton, \(E-AT\) therefore annihilates \(F(q)=(I+qT)^{-1}V\). Consequently \((A+qE)F(q)=AV=0\), and \(F(0)=V\). This certifies independent formal lifts of **every** classical highest-weight vector, without relying on sampled ranks.

In fact, \(EV\) had ranks \(2,1,1\): no nonzero classical vector survives *unchanged*, yet all lift. The loss hypothesis is ruled out for these three types; the general conjecture remains open.
