REPORT:
**No counterexample exists in the tested family** \(w=(r,1^a,2,1^b)\) for \(13\le r\le24\), \(0\le a\le4\), and **every** \(b\ge0\). The exact computation supports Conjecture 5.1 but does not settle it for other multiplicity words.

At \(b=0\), the 60 words gave 690 nonzero slices and 30 zero slices. Whole-line Sturm counts found **4,067 simple negative roots** across the nonzero slices, accounting for their full degrees. For example, \(w=(13,2)\), \(i=0\), gave ascending coefficients \((1,559,15106,67158,67158,15106,559,1)\), with Sturm variations \(7\) at \(-\infty\) and \(0\) at \(+\infty\).

The certificate for **unbounded \(b\)** used the reduced tree enumerator \(P\) immediately after the doubleton. For each of the 60 words, let \(m=\lfloor(r+a+2)/2\rfloor\) and \(H_q(s)=P(s+q,s-1,s+1)\). Exact interpolation gave an even discriminant \(\operatorname{disc}_s H_q\) of degree \(m(m-1)\) in \(q\). Descartes subdivision or exact real-root isolation found **no real discriminant zeros**. At one rational sample per pencil, the Sturm variations were \((m,0)\), so \(H_q\) has \(m\) simple real roots for every real \(q\).

Translation, scaling, and closure then give hyperbolicity in direction \((1,1,1)\). Since \(P\) is positive throughout the positive orthant, that orthant lies in its hyperbolicity cone, giving real stability. Singleton insertion preserves this stability, as do coefficient extraction in \(X\) and specialization \(Z=1\) for nonzero slices. Thus no trailing singleton run can produce a failing slice from any of these 60 prefixes.
