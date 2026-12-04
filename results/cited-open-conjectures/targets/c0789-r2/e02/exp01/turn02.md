REPORT:

**No counterexample exists in the proposed seven-layer family at \(s=24\).** Exactly 36 of the 1,849 pairs \((d,b)\) passed the within-layer test. Across all \(36\cdot43^2=66{,}564\) surviving tuples \((d,b,t,u)\), **not one** attained all 86 required differences in even one nonzero layer.

| Case | \((d,b,t,u)\) | Distinct differences in layers \(0,\ldots,6\) | Total |
|---|---|---|---:|
| Best for the supplied seed | \((9,15,20,8)\) | \(84,61,61,60,60,61,61\) | 448/600 |
| Best in the family | \((8,19,24,5)\) | \(84,58,64,62,62,64,58\) | 452/600 |

There is also a translation-independent certificate. Write \(M_i=\sum ex\) over marks in layer \(i\), modulo 43. Since \(\sum e=5\) in layer 0 and vanishes elsewhere, the signed coordinate sum of the ordered differences in layer \(r\ne0\) is \(5(M_r-4^rM_{-r})\). Exact coverage requires this to vanish: each coordinate must occur with both signs. Layers 1 and 2 therefore require \(M_1=4M_6\) and \(M_2=16M_5\). But the generation rule gives \(M_2=6M_1\) and \(M_5=6M_6\), forcing \(4M_6=16M_6\), hence \(M_6=M_1=0\). Since \(M_1=-d\), this forces \(d=0\), and the two layer-1 marks then give the forbidden difference \((0,0,-1)\).

This rules out the construction, not order \(24\) in general. Payne’s conjecture remains unrefuted by this test.
