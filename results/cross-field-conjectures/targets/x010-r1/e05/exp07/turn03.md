REPORT:

The vertical-side hypothesis is ruled out for **every** \(2<z<4\), including \(z=3\). At \(\rho=2\), the dictionary, the dictionary enlarged by \((2,z)\), and the unrestricted polygon all have the same upper moment frontier. Its vertices, in increasing \(A\), are
\[
(0,5/2),\qquad (26/19,28/19),\qquad (2,2/3).
\]
Thus \(s_W(P,2)=L_S(P,2)=58/41\). This settles the proposed polygon, not the general conjecture.

**Exact upper certificate.** Every design satisfies \(Eu=Ev=Euv=0\) by (2.1). Consequently the expectations of the following three polynomials are exactly the indicated facet slacks:

| Facet slack | Polynomial with that expectation | Value at \((2,z)\) |
|---|---|---|
| \(2-A\) | \((u+2)(1-u+v/2)\) | \(2(z-2)\) |
| \(10-3A-4B\) | \((10+3u-4v)(1-u+v)\) | \(4(4-z)(z-1)\) |
| \(58-23A-18B\) | \(58-35u+40v+29uv-23u^2-18v^2\) | \(2(4-z)(9z-13)\) |

Each affine factor in the first two rows is nonnegative at all six vertices, hence throughout \(P\). The last polynomial is concave: its negative Hessian has first principal minor \(46\) and determinant \(815\). Its vertex values in the given order are \(0,0,0,20,0,0\). These certificates therefore cover the **whole polygon** without needing to discard any algebraic dictionary sites. Moreover, every entry in the last column is strictly positive on \(2<z<4\): positive mass at the added site makes every listed inequality strict, regardless of whether \(D_x>2p_x\).

**Exact attainment.** In each row below, divide both masses and conductances by the stated denominator. Sites are numbered from 1 within each row; unlisted cables have zero weight. Substitution gives (2.1) at every site.

| Sites in order | Mass numerators | Cable numerators | Denominator |
|---|---|---|---:|
| \((0,-1),(0,5/2)\) | \(35,14\) | \(J_{12}=20\) | 49 |
| \((-2,1),(0,-1),(1,0),(2,4)\) | \(4,8,6,1\) | \(J_{12}=4,\ J_{23}=8,\ J_{34}=2\) | 19 |
| \((-2,-2),(-2,1),(1,0)\) | \(9,18,54\) | \(J_{12}=8,\ J_{13}=6,\ J_{23}=12\) | 81 |

The rows attain the three frontier vertices respectively, using only polygon vertices and one axis crossing. Mixing adjacent rows fills both certified edges. In particular, mixing the last two rows in proportions \(38:3\) gives \(A=B=58/41\), attaining the upper bound \(23A+18B\le58\) on the diagonal.
