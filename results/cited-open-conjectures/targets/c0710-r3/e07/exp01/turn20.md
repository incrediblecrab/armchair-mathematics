REPORT:

**No counterexample.** The benchmark \(1+24i\) has exactly 12 square indices in \(0\le i<57\): \(0,1,2,5,7,12,15,22,26,35,40,51\). The next is \(57\). No 13-hit progression was found, and the proposed rank-zero quotient test is exhausted at this window length.

The reciprocal-pair census gave **113 primitive six-index shapes** up to reflection, with 114 pairings and 228 elliptic quotients. On 223 quotients, the point above \(z=1\) has infinite order, ruling out rank zero. This includes both quotients of the proposed example \((0,1,2,11,17,35)\). The other five quotients have rank zero, and **none of their seeds can be realized**, for either sign of \(q\).

Here are the exact certificates. Write \(t=-a/q\) and \(E:Y^2=X(X-B)(X-C)\). In each row, the pullback of the cubic is a rational square factor times \(\prod_{i\in S}(t-i)\). Lifting all rational torsion and checking the pole separately leaves only the indices in \(S\) and the two additional values shown.

| Six-index seed \(S\) | \(X(t)\) | \((B,C)\) | Additional \(t\) tested |
|---|---|---|---|
| \((0,2,9,10,27,34)\) | \(-50(t-2)(t-9)/(t-30)^2\) | \((-1,-2500)\) | \(18,30\) |
| \((0,3,5,27,30,35)\) | \(6t(t-35)/(t-15)^2\) | \((-4,-9)\) | \(-45,15\) |
| \((0,10,15,18,25,42)\) | \(-6(t-10)(t-15)/(t-30)^2\) | \((-1,-36)\) | \(150/7,30\) |
| \((0,16,17,18,25,50)\) | \(9t(t-16)/(t-20)^2\) | \((17,81)\) | \(50/3,20\) |
| \((0,18,25,26,27,50)\) | \(-2(t-18)(t-25)/(t-30)^2\) | \((-1,-4)\) | \(450/17,30\) |

In row order, real and modular 2-isogeny descent bounded the two image sizes by \(4\) and \(1\), using moduli \((5,17,64),(3,5),(5,64),(3,17),(64)\). The descent root was \(17\) in row four and \(0\) elsewhere. Good reduction at \(11,7,11,5,5\), respectively, bounded torsion by eight; eight rational points were exhibited on each curve. For every remaining \(t=n/k\), some product \((ki-n)(kj-n)\) was negative or nonsquare, impossible for two square terms. This check included zero terms.

The five seeds give **148 impossible six-index placements** in \([0,56]\). The first three already contain excluded four-index patterns. After the reconstructed cuts, the last two exclude **48 and 6 distinct 13-index sets**, respectively, or **19 and 3** up to translation and reflection. Every four-index subset of all 54 had an explicit positive-difference progression witness, and none was eliminated by a rank-zero symmetric-six quotient. The historical five-shape and join tables were unavailable, so **54 is not a verified count of exclusions new after all prior cuts**. The positive-rank cases remain undecided; this does not prove \(Q(57)=12\).
