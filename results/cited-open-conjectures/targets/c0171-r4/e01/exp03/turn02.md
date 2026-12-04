REPORT:
**No counterexample was found.** For every \((r,t)\in\{8,12,20\}\times\{4,8,12\}\), the smallest sampled \(R-\mathrm{rad}\) was exactly \(2\sqrt2-2\approx0.828427\). Of 90,000 proposed mutations, 18,824 preserved the constraints. The minimum used the actual BFS radius, which was \(s=r+t/2-1\), strictly above the required floor \(r\) in all nine cases.

An explicit minimizer for each pair is the cycle \(v_0,\ldots,v_{2s-1},v_0\) with two new vertices, each adjacent only to \(v_1\) and \(v_{2s-1}\). Every vertex has eccentricity \(s\): the new vertices duplicate \(v_0\)’s neighborhood, so they do not shorten any cycle distance, and each is distance \(s\) from \(v_s\). The only nonzero degree-pair counts are \(h_{22}=2s-4\) and \(h_{24}=8\). Thus
\[
R-\mathrm{rad}=\frac{2s-4}{2}+\frac8{\sqrt8}-s=2\sqrt2-2>0.
\]

Increasing \(t\) raised the best sampled radius but did not shrink the gap. This search gives no evidence against the inequality; its constant positive minimum is not a proof for the full family.
