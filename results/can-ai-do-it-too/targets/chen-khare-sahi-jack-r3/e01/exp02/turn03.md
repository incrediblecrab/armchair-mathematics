REPORT:

**The appended-zero hypothesis fails for all three covers.** For \(k=3,4,5\), the derivative-separation problem is exactly infeasible. More strongly, \(D_k(\tau)\in JS^2(\mathbb R_{\ge0})\) throughout \(2\le\tau\le 9/4\). Thus none of these covers gives a counterexample immediately above \(\sigma=2\).

Write \(D_k(t)=J_{(k+1,k-1,0)}(t)-J_{(k,k,0)}(t)\), with \(J\) normalized at \(\mathbf1_3\) and \(\alpha=1/t\). Abbreviate \(J_a(2)-J_b(2)\) by \([a/b]\), omitting commas and trailing zeros in shapes. The enumeration gave 57, 286, and 1277 degree-\(2k\) products containing a cover difference, respectively. The following exact identities certify infeasibility: each row gives
\[
D'_k(2)=aD_k(2)+\sum_j b_jG_j.
\]

| \(k\) | \(a\) | Products \(G_j\), in order | Coefficients \(b_j\), in order |
|---|---:|---|---|
| 3 | \(-508/1995\) | \([411/321],\ [21/111]^2,\ [33/321]\) | \(117/1520,\ 231/38000,\ 453/10640\) |
| 4 | \(-108271/278880\) | \([2/11][321/222],\ [21/111][32/311],\ [521/431],\ [44/431]\) | \(6769/332000,\ 161/20750,\ 567/3320,\ 2601/66400\) |
| 5 | \(-13040605/24914043\) | \([21/111][421/331],\ [21/111][331/322],\ [622/532],\ [631/541],\ [32/311]^2,\ [55/541]\) | \(2157981/49432625,\ 4376463/1581844000,\ 10926/9886525,\ 8425629/31636880,\ 14392/1977305,\ 5071541/142365960\) |

All \(b_j>0\). Hence any \(L\) nonnegative on the products and vanishing on \(D_k(2)\) must satisfy \(L(D'_k(2))\ge0\), ruling out the requested value \(-1\).

**Finite-interval check.** With \(u=\tau-2\), I solved the monomial-coordinate identities
\[
D_k(2+u)=c_0(u)D_k(2)+\sum_j c_j(u)G_j
\]
over \(\mathbb Q(u)\) and verified every coordinate. To reconstruct the coefficients, use the displayed products as columns after \(D_k(2)\); retain the monomial rows dominated by \((k+1,k-1,0)\), in descending lexicographic order, dropping the last. The resulting square matrices have ranks \(4,5,7\), respectively.

At \(u=0\), \(c_0(0)=1\) and \((c_j/u)(0)=b_j>0\). For \(c_0\) and each \(c_j/u\), normalize numerator and denominator separately by their constant terms. On \([0,1/4]\), the minimum Bernstein coefficients across these numerators were respectively \(1,\ 11089/13248,\ 91091/185040\); the denominator minimum was \(1\) in every case. This proves nonnegativity on the whole interval, not just at sampled parameters. The computation makes no claim for these covers beyond \(9/4\).
