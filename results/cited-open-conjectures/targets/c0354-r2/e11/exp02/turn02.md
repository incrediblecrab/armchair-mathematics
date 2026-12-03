REPORT:

**No counterexample. Every genuine partial swap in this construction is strictly smaller than the balanced disjoint product.** The rare-slice family does approach the global product benchmark \(M\): its relative deficit is asymptotic to \(3/(4a)\).

The exact exclusion works for **any choice of additions**. Put \(k=h-1\). Two private \(k\)-sets on opposite singleton traces violate \(t\)-intersection exactly when they cover the private block, since \(2k=m+t-1\). All other trace pairs meet the threshold automatically. The bipartite graph of covering pairs on two copies of the \(k\)-level is regular of degree \(\binom{k}{t-1}>0\). Counting edges from \(u\) additions to their required deletions gives \(u\le d\le K\). The four trace counts then give the exact certificate
\[
M-|\mathcal F|
=2d(K-d)+(d-u)(2H_0+d+u)\ge0.
\]
Equality requires \(u=d=0\) or \(u=d=K\): no swap or a complete swap. Exhaustive enumeration at \(a=4,8\) gave exactly these two ties among \(8\) and \(2{,}097{,}152\) choices, respectively. The best proper swaps lost \(7\) and \(57\) sets.

**Explicit rare-slice check:** At \(r=14\), \((n,p,q)=(120,30,30)\). Each private block has 59 positions. Add the 44-sets avoiding the first 14 and delete the 44-sets containing all 14; exchange the shared bits for the zero factor. This gives \(u=45\), \(d=344867425584\). Exact enumeration by shared trace and private counts inside and outside the first 14 positions gave minimum factor intersection \(30\) and
\[
|\mathcal F|=5972393967711450678910998241,\qquad
M=6012775455977759968768053136.
\]
There is a small-parameter caveat: at \(r=2,3,5,\ldots,13\) the addition slice is empty, so its actual deletion neighborhood is empty even when the displayed binomial for \(d\) is positive. At \(r=4\) there are only three private positions.

The balanced benchmark was verified against every split through \(r=28\). It is also global for all these dimensions: fixing \(t\), put \(W_s=w(t+2s,t)\), \(W_{-1}=0\), and \(D_s=W_s-W_{s-1}\). Equation (3.9) gives
\[
R_s=\frac{D_{s+1}}{D_s}=1+\frac{t(t-5)-6s}{4(s+1)(s+t)}.
\]
Whenever \(R_s>1\), all earlier ratios are larger, so summing the increments gives \(W_s>R_sW_{s-1}\); this holds directly when \(R_s\le1\). Thus \(W_{s+1}/W_s\) decreases, and (1.3) places the maximum at \(a+a\).

Finally, at \(r=42\), \(a=176780\), exact integer arithmetic gave
\[
0.748744\le a(M-|\mathcal F|)/M<0.748745.
\]
The limit \(3/4\) follows because \(r^2/a\to0\): the binomial ratios give \(d/K\sim(3/4)^r\sim1/a\) and \(u/K\sim(1/4)^r\), while the tail ratios give \(H_0/K\to1/2\) and \(H_1/K\to3/2\). The swaps therefore approach the benchmark **from below**; they do not settle the conjecture outside this construction.
