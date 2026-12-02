REPORT:

**No counterexample in the specified family.** All 704 labeled instances produced a cubic \(G\) with three distinct negative roots: 2 instances had rank 7 and 702 had rank 8. There were 32 distinct \(G\)’s and no degree drops.

I enumerated flats by the single-element rank-increase test, solved \(CH^*=A\) on those flats, and independently recomputed \(G\) from flag counts using Theorem 4.9. A single exact sign certificate covers every instance: the componentwise minima of
\[
\bigl(\operatorname{lc}(G),\;8G(-1/2),\;-4096G(-1/16),\;G(0)\bigr)
\]
were \((1385,1224,12160,1)\). Thus every cubic has one root in each of \((-\infty,-1/2)\), \((-1/2,-1/16)\), and \((-1/16,0)\). Under \(t=x/(1+x)^2\), each lifts to a negative reciprocal pair of zeros of \(H^*\); in rank 8 the remaining zero is \(-1\).

The **minimum \(\operatorname{disc}(G)/G(0)^4\)** was \(\frac{4581335239633}{2401}\), attained exactly twice: over \(\mathbb F_2\), with \(S=\varnothing\), for either contraction. Both gave \(G(t)=7+699t+3986t^2+1385t^3\). Among rank-8 cases the minimum was \(\frac{95836204321031565}{4477456}\), attained, for example, over \(\mathbb F_2\) with \(C=\{123,124\}\), \(S=\{125,126,134\}\), and \(G(t)=46+6971t+67195t^2+69765t^3\).

The field dependence was real but did not change root counts. In every paired comparison, the **only** subset whose rank changed was the set of all eight surviving original faces with no added faces; its rational rank was one higher. For all 350 pairs with \(S\ne\varnothing\), the difference was exactly \(G_{\mathbb Q}(t)-G_{\mathbb F_2}(t)=1+240t+3072t^2+3968t^3\). This rules out the proposed counterexample mechanism for the tested parameters, not for arbitrary matroids.
