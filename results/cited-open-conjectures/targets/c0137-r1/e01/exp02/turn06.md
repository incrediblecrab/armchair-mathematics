REPORT:

**No counterexample.** For every prime \(5\le p<3000\) and every \(a,b\ge0\), the pair \((3pL,6pL)\), \(L=3^ap^b\), satisfies the conjecture. The proposed pair \((279,558)\) has irreducible non-cyclotomic part of degree \(180\). More generally, increasing the lift height cannot create a first counterexample in this family.

**Exact stripping and base search.** Put \(N_p(Y)=(1+Y)(1+Y^p)-Y^{(p+1)/2}\). Exact cyclotomic division gives
\[
H_p(Y)=\frac{N_p(Y)}{\Phi_3(Y)\Phi_{12}(Y)^\epsilon},
\qquad \epsilon=\mathbf1_{p\bmod24\in\{5,19\}}.
\]
Both removed factors occur only once when present; the angular bound excludes orders above \(25\). The non-cyclotomic part of the original sum is exactly \(2H_p(x^{2L})\). For \(p=5\), \(H_p=1\). For **all 427 primes** \(7\le p<3000\), exact factorization or modular factor-degree tests on the half-degree trace polynomial certified \(H_p\) irreducible.

**Certificate for \((279,558)\).** Here \(H_{31}=N_{31}/(Y^2+Y+1)\), and direct computation gives \(\Phi_{279}(x)+\Phi_{558}(x)=2H_{31}(x^6)\), with no cyclotomic divisor. Define \(T\) by \(H_{31}(Y)=Y^{15}T(Y+Y^{-1})\). Its irreducible factor degrees are \((1,14)\) modulo \(2\) and \((4,11)\) modulo \(3\). These admit no common proper factor degree, so \(T\) is irreducible over \(\mathbb Q\). Since \(T(1)=-2\) and \(T(2)=1\), it has a real root \(z\in(1,2)\); the negative discriminant of \(Y^2-zY+1\) then proves \(H_{31}\) irreducible.

**Why all lift heights are covered.** Write \(S_j\) for the \(j\)-th root power sum of \(H_p\). If a root \(\alpha\) of irreducible \(H_p\) were \(\beta^r\) in \(\mathbb Q(\alpha)\), then \(S_{rj}-S_j\) would be divisible by \(r^2\): apply the integer-matrix congruence \(\operatorname{tr}(A^{r^2})\equiv\operatorname{tr}(A^r)\pmod{r^2}\) to multiplication by the algebraic integer \(\beta^j\). The exact obstructions are:

| Prime \(r\) | Index \(j\) | \(S_{rj}-S_j\) |
|---|---:|---:|
| \(2\) | \(1\) if \(\epsilon=0\), else \(3\) | \(2+4\epsilon\) |
| \(3\) | \(1\) | \(-3\) |
| \(p\equiv3\pmod4\) | \(1\) | \(-2p\) |
| \(p\equiv1\pmod4\) | \(2\) | \(-p(p-5)(p-7)/12\) |

These follow from \(S_n=-n[Y^n]\log H_p(Y)\) and were checked by Newton sums for every tested prime. To reproduce the \(p\)-rows, the cyclotomic contributions cancel because raising to \(p\) permutes their roots. In \(\log N_p\), only the first three powers of \(Y^{(p+1)/2}/((1+Y)(1+Y^p))\) can contribute through degree \(2p\).

None of the displayed differences is divisible by \(r^2\) for \(p\ge7\). Since \(4\nmid 2L\), Capelli’s binomial criterion excludes every lift-induced split. Thus **only a reducible base \(H_p\) at an untested prime remains possible** in this search; the evidence supports the conjecture here, not a proof of it in general.
