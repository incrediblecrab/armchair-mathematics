REPORT:

No counterexample. The benchmark has 12 squares at each of \(N=55,56,57\). The four-term arithmetic-progression projection excluded **0** masks from the reconstructed 64,509-mask pool. Allowing other certified forbidden patterns of pair sums excluded **8,860 of the 35,591** later survivors, but **all 8,860** were also excluded by testing quartets of original indices directly.

The four-AP search found 16,361 nondegenerate lines with at least four pair points from \([0,56]\). Their four-term progressions of sums gave 522 distinct forbidden index sets: 508 of size eight and 14 of size six, since a diagonal product \((a+iq)^2\) needs no hit at \(i\). For example, the pairs \((0,26),(18,25),(30,30),(27,50)\) satisfy \(17ij=450(i+j)-11700\), with sums \(26,43,60,77\). If \(\{0,18,25,26,27,50\}\) all hit, Fermat’s theorem forces \(17a=-450q\); then the terms at 0 and 50 have opposite signs. **None** of the 522 sets occurred in the 64,509 masks, including the supplied eight-index control.

**An obstruction with measured coverage.** Exactly **1,134** of the 35,591 later survivors contain \(\{15,31,35,51\}\). Take the pairs \((15,31),(27,27),(39,39),(35,51)\). They satisfy \(ij=33(i+j)-1053\), with sums \(46,54,78,86\). Their products would therefore be squares at offsets \(\{0,1,4,5\}\) with step \(D=8q(a+33q)\). If \(D=0\), the original terms at 15 and 51 are \(-18q\) and \(18q\), so they cannot both hit.

For \(D\ne0\), dividing the first product by \(D\) gives a rational \(t\) with \(w^2=t(t+1)(t+4)(t+5)\). For \(t\ne0\), \(X=4+20/t,\ Y=20w/t^2\) gives \(Y^2=X(X+1)(X+16)\). Full 2-descent gave cumulative constraint ranks \(1,4,6,6\) on eight square-class columns at \(\infty,2,3,5\); local Kummer bases were witnessed respectively at \(X=(-1),(-1,3,-4),(-1,1),(-1,1)\). Thus the curve has rank zero. Its eight rational points have \(X=\infty,0,-1,-16,4,-4\), with both signs at \(4,-4\); the good-reduction orders at 7 and 11 are 8 and 16. Restoring \(t=0\), the complete finite list is \(-5,-4,-5/2,-1,0\). None makes \(t,t+1,t+4,t+5\) squares under a common nonzero scaling.

The direct-quartet control left **10 masks**. None supports five simultaneous pair products on an enumerated nondegenerate line. Every projected quartet they do support admits positive squares, as these exact witnesses show:

| Normalized pair sums \(S\) | \((a,q)\) with \(a+sq\) square for every \(s\in S\) |
|---|---:|
| \(0,1,25,28\) | \((36,13)\) |
| \(0,1,25,33\) | \((289,3192)\) |
| \(0,1,49,55\) | \((29241,28840)\) |
| \(0,3,27,35\) | \((89401,25960)\) |

These are witnesses for the **pair sums**, not for the original 13 hits. Thus a forbidden-sum-pattern test alone cannot eliminate any of the last ten masks on the enumerated lines. The evidence favors equality, but this experiment does not settle \(N=55\)–\(57\).
