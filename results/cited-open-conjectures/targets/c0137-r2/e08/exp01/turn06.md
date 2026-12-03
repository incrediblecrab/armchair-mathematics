REPORT:

**No counterexample.** For distinct \(n,m>1\) with \(\varphi(n)=\varphi(m)\), exactly 14 unordered pairs have an irreducible non-cyclotomic reciprocal factor of degree \(2\), \(4\), or \(6\). In every case that factor occurs once and is the **entire** non-cyclotomic part. This rules out the proposed route, not counterexamples of higher degree.

| Factor degree | All pairs \((n,m)\), with \(n<m\) |
|---|---|
| 2 | \((3,4),(4,6),(5,8),(8,10)\) |
| 4 | \((5,12),(7,9),(8,12),(10,12),(14,18),(16,20)\) |
| 6 | \((7,18),(9,14),(15,16),(16,30)\) |

The search enumerated **1,481** primitive irreducible non-cyclotomic lifts \(f=x^d g(x+x^{-1})\): 4 quadratics, 65 quartics, and 1,412 sextics. For \(R_j=|\operatorname{Res}(f,\Phi_j)|=1\), the Möbius-product estimate and a two-logarithm bound gave \(j<10^{80}\). Certified rational enclosures of the unit-root angles tightened this to candidate-specific windows; the largest index surviving the index and totient bounds was \(53{,}130\). Across **890,019 factor–index tests**, exactly 14 equal-totient pairs had opposite residues at both evaluation points \(x=\pm32\) modulo \(f(\pm32)\). Exact polynomial division confirmed all 14, each with \(R_n=R_m=1\). The eight exceptional mirror indices \(n=3,5,7,9,15,21,31,63\) yielded no additional hit. A separate check found no nonreciprocal quadratic accompanied by its reversal.

All 14 residuals have leading coefficient \(2\) and all their roots on the unit circle; none is cyclotomic. For example, the hit with two cyclotomic factors strips exactly as
\[
\Phi_{16}(x)+\Phi_{20}(x)
=\Phi_3(x)\Phi_6(x)\,(2x^4-3x^2+2).
\]
The quartic is irreducible over \(\mathbb Q\). Thus even this three-factor sum leaves only one positive-degree factor after cyclotomic removal.
