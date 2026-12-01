REPORT:

**No F5 counterexample was found.** Every dual Chow polynomial tested had only simple, strictly negative zeros. The strongest evidence is exhaustive: for the triangle switch, all **230,230** positive labeled weight vectors of total at most 26 were tested on both sides. They produced **50,745 distinct polynomials**. At each fixed total, all of them shared a single set of negative-root brackets for their gamma polynomials.

**An exact certificate covers all 11,513 degree-22 polynomials at once.** Write \(H^*(x)=(1+x)^{22}G(x/(1+x)^2)\). Each \(G\) has degree 11. Starting at \(0\), then taking \(-2^j\) for
\[
j=-22,-12,-8,-6,-4,-3,-2,-1,0,2,
\]
and ending at \(-\infty\), the signs of every \(G\) alternate, starting positive. The finite signs were evaluated by integer arithmetic after clearing denominators. Thus each \(G\) has eleven distinct negative roots. Each lifts to two distinct negative roots of \(H^*\), accounting for its full degree.

On the prescribed ray \((m,5,5,h,h,h)\), both switches passed for \(h=2,3\) and \(m=1,\ldots,40,48,56,64,80,96,128\), reaching degree **143**. The switch was detectable but did not destroy real-rootedness: throughout the exhaustive enumeration, changing \(s=1\) to \(s=2\) strictly increased every coefficient of both \(H^*\) and \(G\). The constant-term increase was exactly the product of the three side-direction weights, hence \(h^3\) on the ray.

| F5 control | Exact result |
|---|---|
| Fano/non-Fano relaxed line | All 124 matched weight triples passed on both sides. For line weights \((2,3,4)\), the degree-9 gamma vectors were \((88,59345,1841316,8416228,5417514)\) and \((112,78200,2442415,11203071,7230462)\). |
| Private triangle-side points | All 40 matched pairs passed, in degrees 16–47. Every switch strictly increased every coefficient of \(H^*\). |
| Binary evaluation seeds | The unweighted seeds are isomorphic by \(y_2\leftrightarrow y_4\), so placement matters. All 816 placements of three extra series elements per seed passed, as did all 65,536 subsets chosen for doubling. Among the doubling patterns the switch left 24,352 gamma vectors unchanged, increased 20,592 coefficientwise, and decreased 20,592. All 21 selected four-point face profiles also passed, through degree 100. |

The shared brackets are stronger evidence than separate root counts: even where the incidence switch changed every coefficient, it did not push roots out of their common intervals. **F5 looks unpromising as a counterexample mechanism.** These finite computations support Conjecture 7.3 but do not settle it for unbounded weights or arbitrary matroids.
