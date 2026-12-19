REPORT:

**The all-ones vector lifts at both \(p=3\) and \(p=5\).** Thus the proposed signed-kernel obstruction is dead at \(n=16\). Neither lift is a tiling complement, and this computation gives no counterexample to the conjecture.

The double-coset matrix \(A\) has 40,384 rows and 2,715,894 nonzero entries. Every row sums to 120, and the double-coset sizes sum to \(20{,}922{,}789{,}888{,}000=16!\). The rational nullity is 334. Starting from 334 independent integral kernel columns, the successive ranks modulo 3 under saturation were \(19,85,147,178,190,190,334\); modulo 5 they were \(106,220,312,333,334\). The lifts below were also checked directly over the integers:

| Lift | Minimum | Maximum | Coordinates with \((Av_p)_D\ne0\) | Coordinates with \((v_p)_D\not\equiv1\pmod p\) |
|---|---:|---:|---:|---:|
| \(v_3\) | −24,261,091,328 | 63,371,345,920 | 0 | 0 |
| \(v_5\) | −864 | 3,456 | 0 | 0 |

**Reconstructible certificate.** Label the leaves \(0,\ldots,15\) in binary order. For \(\lambda\vdash16\), let \(c(\lambda)=\sum_{(i,j)\in\lambda}(j-i)\). With \(E\) the set of distinct nonzero \(c(\lambda)\), form the rational zero-eigenspace projector
\[
P=\prod_{e\in E}(I-A/e).
\]
Write \(u_i\) for the indicator of the single double coset \(Hg_iH\), using these permutations in one-line notation:
```text
g1 = [0,11,2,9,8,1,4,13,10,3,12,5,6,15,14,7]
g2 = [0,9,2,5,4,1,8,3,6,15,10,13,12,7,14,11]
g3 = [0,13,8,5,4,1,2,15,12,9,10,7,6,3,14,11]
g4 = [0,13,8,3,4,15,10,7,2,1,6,5,12,9,14,11]
```
Let \(w\) indicate the subgroup preserving the **unordered** partition into four consecutive blocks of four leaves. The verified integer vectors are
\[
v_3=186{,}810{,}624{,}000\,P(u_1+2u_2+2u_3-2u_4),
\qquad
v_5=378{,}000\,Pw.
\]
In particular, \(v=6v_5-5v_3\) satisfies \(Av=0\) and \(v\equiv\mathbf1\pmod{15}\). Hence \((\mathbf1-v)/15\) is an explicit **signed integer** solution to \(Ax=8\mathbf1\); it does not certify unique coverage by a subset of \(S_{16}\).
