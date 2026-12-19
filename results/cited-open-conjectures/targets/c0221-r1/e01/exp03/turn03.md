REPORT:

**No counterexample in any of the six bidegrees.** In the all-even-column block of \(G(2,4)\), \(\ell=2\), the rank at formal \(q\) equals the classical rank in every case. Thus the proposed rank-jump mechanism is ruled out in these bidegrees, not just undetected at \(q=1\).

| Bidegree | Matrix shape | Rank at \(q=0,1,\mathrm{formal}\) | Harmonic dimension |
|---|---:|---:|---:|
| \((4,4)\) | \(197\times283\) | 187 | 10 |
| \((5,3)\) | \(176\times249\) | 166 | 10 |
| \((5,5)\) | \(464\times911\) | 460 | 4 |
| \((6,4)\) | \(444\times855\) | 440 | 4 |
| \((6,6)\) | \(1016\times2571\) | 1015 | 1 |
| \((7,5)\) | \(960\times2407\) | 959 | 1 |

**Exact certificate for formal equality.** The raising matrix \(M(q)\) used all orders \(2,4,6,8\). Its column \((\mathbf d,A)\) adds \(1+q|A_j|\) to the row obtained by adding \(\mathbf d\) to column \(j\) of \(A\). Write \(K_i=\ker M(i)^\mathsf T\) and \(S_t=K_1+\cdots+K_t\). Exact rational elimination gave the following equal dimensions, certifying \(K_0\subseteq S_t\):

| Bidegrees | \(t\) | \(\dim S_t=\dim(S_t+K_0)\) |
|---|---:|---:|
| \((4,4),(5,3)\) | 3 | 23 |
| \((5,5),(6,4)\) | 4 | 14 |
| \((6,6),(7,5)\) | 1 | 1 |

For any \(v_0\in K_0\), choose \(v_i\in K_i\) so that \(\sum_{i=0}^t v_i=0\). Then
\[
F(q)=\sum_{i=0}^t v_i\prod_{\substack{0\le j\le t\\j\ne i}}(q-j)
\]
has degree at most \(t-1\). Since \(M(q)\) is linear in \(q\), \(M(q)^\mathsf T F(q)\) has degree at most \(t\) and vanishes at all \(t+1\) nodes, so it is identically zero. As \(F(0)=(-1)^t t!\,v_0\), an entire classical basis lifts to independent formal harmonics. Specialization at zero gives the opposite dimension bound. Higher even orders impose no further formal constraints by the paper’s commutator relation.

The surviving dimensions drop from \(10\) to \(4\) to \(1\) in both the classical and deformed spaces. In the two total-degree-12 tests, the surviving line is actually independent of \(q\). These results support the conjecture on the tested block; they do not settle it elsewhere.
