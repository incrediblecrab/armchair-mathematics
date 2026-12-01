REPORT:

No counterexample: **all 2,022 parameter pairs have exactly \(n-4\) distinct negative zeros of \(H^*\)**. This holds for every labeled choice of retained lines with those counts. The two line corrections weaken the Eulerian separator signs, but even the worst corner retains more than 93% of the uniform signed evaluation.

Let \(R\) be the minimum of \(\Gamma_{i,j}(-e_\ell)/\Gamma_{0,0}(-e_\ell)\) over each rectangle and all its Eulerian separators. The last column gives an exact floor, not a floating-point estimate.

| \((k,q)\) | \(n\) | \(\deg\Gamma\) | Integer pairs | Min \(\Gamma(0)\) | \(\lfloor 10^9 R\rfloor\) |
|---|---:|---:|---:|---:|---:|
| (4,5) | 20 | 8 | 130 | 829 | 930836232 |
| (4,7) | 28 | 12 | 250 | 2589 | 939993285 |
| (5,7) | 35 | 15 | 300 | 5319 | 944349774 |
| (4,11) | 44 | 20 | 610 | 11197 | 940215433 |
| (5,11) | 55 | 25 | 732 | 22769 | 958057929 |

I computed each one-line correction by grouping dual flats by their numbers \(a,b\) of points inside and outside the marked line. A fixed flat of type \((a,b)\) contains \(\binom ac\binom bd\) subflats of each flat type \((c,d)\). Applying Propositions 4.6–4.7 with these multiplicities gave integer \(H^*\) coefficients; the uniform computation agreed with Proposition 6.9 in all five cases.

**Exact certificate.** Dyadic intervals of width at most \(2^{-256}\) isolated every Eulerian \(\Gamma\)-root. Integer interval evaluation certified all 320 corner inequalities \((-1)^{\ell-1}\Gamma_{i,j}(-e_\ell)>0\), and all 20 corner leading coefficients were positive. By affinity in \(i,j\), these signs hold throughout each rectangle. Thus \(\Gamma\) has one simple root in each gap between consecutive Eulerian roots and one farther from zero than the outermost root. Each lifts to two distinct negative reciprocal zeros of \(H^*\), with one additional simple zero at \(-1\) when \(n\) is odd.

Both corrections strictly reduced the signed evaluation at **every** separator. In all five rectangles the unique worst ratio occurred with every line retained, at the outermost separator. H1 is therefore ruled out as a counterexample source over the specified ranges; the evidence favors Conjecture 7.3 without settling it.
