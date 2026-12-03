REPORT:

**None of the six parameter pairs is a counterexample.** For \(\mu=(a,a,4,3,1^{a-4})\) and \(\lambda=(3^a,2,1)\), let \(F(q)=[s_\lambda]J_\mu(x;q,q^k)/(1-q)^{|\mu|}\). Every coefficient on each listed support is strictly positive, both endpoint coefficients are \(1\), and every coefficient outside the support is zero.

| \(a\) | \(k\) | Reciprocity exponent \(D\) | Exact support | \([q^{\lfloor D/2\rfloor}]F\) |
|---:|---:|---:|:---:|---:|
| 4 | 3 | 114 | 4–110 | 221,617,322,898 |
| 4 | 4 | 150 | 4–146 | 17,208,922,167,050 |
| 5 | 3 | 143 | 5–138 | 160,026,637,269,829 |
| 5 | 4 | 187 | 5–182 | 29,282,994,546,211,224 |
| 6 | 3 | 177 | 7–170 | 78,617,418,739,507,088 |
| 6 | 4 | 230 | 7–223 | 41,914,708,920,942,205,074 |

The computation used one-variable horizontal-strip branching for \(E_\mu P_{\mu'}[(1+q+\cdots+q^{k-1})Y;q^k,q]\), then took the six-term Weyl alternant for \(\lambda'=(a+2,a+1,a)\). Signed integer coefficients were recovered exactly through \(\lfloor D/2\rfloor+2\); reciprocity supplied the upper half and agreed on the overlap. For the seed \(a=5,k=3\), the coefficients starting at degree \(5\) are \(1,21,227,1679\), and \(F(1)=4,788,381,646,540,800\).

The alternant cancellation produces no negative coefficient or internal zero in these six cases. This rules out the proposed finite search, not the family at other parameters or Haglund’s conjecture in general.
