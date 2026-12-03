REPORT:

Every 58-term sequence in \(C_5^7\) with profile \((4^{11},3^4,1^2)\) whose eleven full sites have affine rank seven has \(N_{30}>0\). The stronger quotient claim holds: **all 625 targets are attained in exactly 18 picks, for every placement of the four triples and two singletons**, including coincidences.

The exhaustive check found that even *before* adding the singletons, at least one of the layers \(16,17,18\) is full. For the normalized simplex, a target \(b\) is missed at length \(L\) exactly when \(L-\sum_{i=1}^4[b_i]_5\notin\{0,1,2,3,4\}\). Adding a triple at \(p\) updates the missed set to \(\bigcap_{j=0}^3(jp+M_{L-j})\). Of **372,965** unordered three-triple placements up to simplex symmetry, only **34** retained a miss in each of the three layers. None of their canonical four-triple extensions did. Adding terms cannot create a miss, so this excludes all **54,572,525** four-triple placement orbits.

If layer \(L\) is full, fix any \(18-L\) singletons and subtract their sum from the target. The full layer supplies the rest. The quotient bound is sharp: put all extras at zero and target zero. Each nonzero basis vector occurs only four times, so none can be used; the eighteen indexed zeros give exactly \(N_{18}^0=1\).

In the original group, the three correcting pairs use twelve picks and can cancel any residual sum in the span of their differences. Together with the eighteen quotient picks this gives a 30-term zero sum. **This profile is ruled out as a source of counterexamples; the general conjecture remains unresolved.**
