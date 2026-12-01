REPORT:

**F17 is ruled out.** Every \(\mathrm{PG}(2,q)\oplus_2\mathrm{PG}(3,s)\) and every \(\mathrm{PG}(5,q)\oplus_2 U_{2,m+1}\) with \(m\ge4\), with the gluing point deleted, has only **simple, strictly negative** dual Chow zeros. This covers both entire families, not just the small-field strips; it supports Conjecture 7.3 without settling it.

I computed the gamma polynomial \(G(t)\) symbolically, with \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\). I counted flags by the two local flat dimensions and their common gluing-point membership. Deletion removes just the marked pair \((p,p)\): every larger marked flat still spans \(p\) after deletion. The flag formula of Theorem 4.9 and the independent recursions of Propositions 4.6–4.7 gave the same discriminant certificates.

| Family | Parameter substitution | Bidegree of \(\operatorname{disc}_t G\) | Positive coefficients | Smallest coefficient | Constant term |
|---|---|---:|---:|---:|---:|
| Two geometries | \(q=2+u,\ s=2+v\) | \((6,12)\) | 91 of 91 | 24 | 41,058,112 |
| Geometry and line | \(q=2+u,\ m=4+v\) | \((58,4)\) | 295 of 295 | 2,100 | 24,127,327,325,689,041,326,505,984 |

The roots also admit **uniform exact separators**. In the first family, \(-4G(-1/2)\) has all 28 shifted coefficients positive, so the two gamma roots lie on opposite sides of \(-1/2\). In the second, \(-64G(-1/4)\) and \(G(-q)\) have all 32 and 34 shifted coefficients positive, respectively. Since \(G(0)\) and the leading coefficient are positive in both families, the cubic has one root in each of \((-\infty,-q)\), \((-q,-1/4)\), and \((-1/4,0)\).

Each negative gamma root \(t\) gives two distinct negative reciprocal Chow roots: \(x=t(1+x)^2\) has discriminant \(1-4t>0\), root product \(1\), and root sum \(1/t-2<-2\). This accounts for all six Chow roots in the geometry–line family; in the two-geometry family the fifth root is \(-1\).
