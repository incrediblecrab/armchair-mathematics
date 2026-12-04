REPORT:

No counterexample exists among length-68 sequences on seven distinct points of full affine span in \(C_9^4\). Every such sequence has a 36-term zero sum. This rules out the hypothesis, not a counterexample to Conjecture 1.1 on another support.

For \(H=2\), the exact search exhausted all 42,974,580 ordered pairs \((u,v)\) outside the fixed affine frame, using 403,827 representatives under frame permutations. For each pair it tested all 924 residual deficit assignments. The largest fitting residual zero-sum length **among \(36,27,18\)** was:

| Residual length | Ordered support/deficit assignments |
|---:|---:|
| 36 | 38,574,224,260 |
| 27 | 1,133,978,680 |
| 18 | 308,980 |
| None | 0 |

Each residual witness extends to 36 using zero, one, or two reserved nine-copy blocks, regardless of their placement. This covers all **1,111,838,333,760** ordered \(H=2\) support/deficit/block assignments. No smaller \(H\) is possible. For \(H=3\), the 41 residual terms reach \(D(C_9^5)=41\) after appending coordinate \(1\), giving a zero sum of length \(9,18,27,\) or \(36\) that the reserved blocks extend to 36. For \(H\ge4\), four blocks suffice directly.

An example where the residual test needs **both** blocks has support \((0,e_1,e_2,e_3,e_4,(0,0,8,2),(0,0,7,3))\) and multiplicities \((26,8,8,8,8,8,2)\). The selection \((18,0,0,6,8,2,2)\) has length 36 and coordinate sum \((0,0,36,18)\equiv0\pmod9\). Independent indexed subset DP gave \(N_{36}=214,719,076,000\).
