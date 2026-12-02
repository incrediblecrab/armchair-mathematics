REPORT:

**No counterexample in 335 complete power towers.** For every prime \(5\le p\le2269\) and all \(a,b\ge0\), the pair \(n=3p\cdot3^ap^b,\ m=2n\) satisfies Conjecture 1.2. The non-cyclotomic part is \(2\) for \(p=5\) and irreducible over \(\mathbb Q\) for every other tested prime. The base test for \(p=2273\) timed out; it did not produce a split.

Write \(L=2\cdot3^ap^b\), let \(\epsilon=1\) for \(p\equiv5,19\pmod{24}\) and \(0\) otherwise, and define
\[
R_p(y)=\frac{(1+y)(1+y^p)-y^{(p+1)/2}}{\Phi_3(y)\Phi_{12}(y)^\epsilon}.
\]
The two starting pairs gave these exact results, retaining the scalar \(2\) as required by the paper’s definition:

| \((n,m)\) | Cyclotomic product removed | Non-cyclotomic part | Degree |
|---|---|---|---:|
| \((261,522)\) | \(\Phi_{72}(x)=x^{24}-x^{12}+1\) | \(2R_{29}(x^6)\), irreducible | 144 |
| \((363,726)\) | \(1\) | \(2R_{11}(x^{22})\), irreducible | 220 |

Both identities were checked directly against \(\Phi_n+\Phi_m\). Exact rational factorization gave a single factor for \(R_{29}(x^2)\) and \(R_{11}(x^2)\), of degrees \(48\) and \(20\). The proposed cubic obstruction also checked: \((R_{29}(4),R'_{29}(4),4^2)\equiv(0,3,2)\pmod7\).

**Increasing the tower height cannot create the first split, even beyond the search bound.** For \(p\ge7\), suppose \(R_p\) is irreducible, and let \(S(j)\) be the sum of the \(j\)-th powers of its roots. If a root \(\alpha\) were a \(q\)-th power in \(\mathbb Q(\alpha)\), then \(q^{2+v_q(j)}\) would divide \(S(qj)-S(j)\): writing \(\alpha=\beta^q\), this follows from the integral Newton-sum identity \(S_\beta(m)=\sum_{d\mid m}d\,c_d\), with \(c_d\in\mathbb Z\). Expanding \(-yR'_p(y)/R_p(y)\) gives a failed divisibility test for every possible \(q\mid L\):

| \(q\) | Condition | \(j\) | \(S(qj)-S(j)\) | Required divisor |
|---|---|---:|---:|---:|
| \(2\) | \(\epsilon=0\) | 1 | \(2\) | \(4\) |
| \(2\) | \(\epsilon=1\) | 2 | \(4\) | \(8\) |
| \(3\) | all | 1 | \(-3\) | \(9\) |
| \(p\) | \(p\equiv3\pmod4\) | 1 | \(-2p\) | \(p^2\) |
| \(p\) | \(p\equiv1\pmod4\) | 2 | \(-p(p-5)(p-7)/12\) | \(p^2\) |

Since \(4\nmid L\), Capelli’s criterion now gives irreducibility of \(R_p(x^L)\) at **every** height. The base tests used exact rational factorization or the trace polynomial \(R_p(y)=y^dH_p(y+y^{-1})\): intersecting modular factor-degree subset sums ruled out every proper factor degree of \(H_p\). A real trace root \(t\in(\sqrt3,2)\) gives \(t^2-4<0\), so lifting from \(H_p\) to \(R_p\) doubles the degree.

Thus the **tower-splitting hypothesis is ruled out**: a counterexample in this family would already have to split at the base. None of the tested bases did. This supports, but does not prove, Nicol’s conjecture.
