REPORT:

No counterexample exists at \(n=29\). The exact search gives \(\max|\mathcal F|=2^d\) for all **662,360 affine classes** with \(2\le d=|\mathbb Z_{29}\setminus B|\le25\), without assuming any symmetry of \(\mathcal F\). Equality is attained by taking all sets containing \(B\). The cases \(d=0,1\) are immediate; the remaining cases have \(|B|\le3\) and follow from the empty-set, interval, and triple results (every pair in \(\mathbb Z_{29}\) is affinely equivalent to an interval).

On the final 37 representatives, there were 88,908 smallest-mask anchors to check. The eligible hole count ruled out excess for 60,390 anchors, a single two-shift matching ruled it out for 21,102 more, and combining two-shift matchings ruled it out for **all 7,416 remaining anchors**. No branching was needed on these representatives.

For an exact example of why combining cuts mattered, take \(B=\{1,2,4,22\}\) and smallest witness mask \(M=\{0,1,2\}\). There are 52,403,933 distinct eligible holes. The cuts on shift pairs \((0,1),(0,2),(1,2)\) gave conflict matchings of sizes 17,109,256, 17,136,845, and 17,109,256. Each matched pair requires an omitted hole. A hole can pay for at most two of the three matchings, because its witness mask separates at most two pairs of shifts in \(M\). Thus at most
\[
52{,}403{,}933-\left\lceil 51{,}355{,}357/2\right\rceil
=26{,}726{,}254<2^{25}
\]
holes can be selected at this anchor.

The two-shift cuts succeeded as upper-bound certificates. The strict-excess hypothesis is ruled out at \(n=29\); the computation does not settle the conjecture for general \(n\).
