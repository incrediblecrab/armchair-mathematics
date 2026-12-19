REPORT:

**No counterexample exists at slack nine.** For every \(p,q\ge1\) and \(n=p+q+9\), the saturated-trace bound and the unsaturated-table certificates give
\[
2^n w(n,p,q)=M
=2\max_{0\le h\le4} L(p+2h,h)\,L(q+8-2h,4-h).
\]
The right side is attained by a product with one free coordinate. This settles the tested hypothesis, not the conjecture at larger slack.

**Saturated traces.** The self-pair tests leave exactly the ten words \(1^r0^{9-r}\), \(0\le r\le9\). After reverse-complementing odd runs, write \(r=2a\). Below the cutoff \(ae\le kd\), the boundary bound is \(U=P_0\), including \(a=0\). At the rational cutoff \(e=kd/a\), exact expansion gives the following gaps, with \(t=p-1\):

| \(a\) | \(P_1-P_0\) at the cutoff |
|---:|---|
| 1 | \((16t^3+204t^2+794t+990)/3\) |
| 2 | \((3t^3+42t^2+197t+286)/4\) |
| 3 | \((3t^3+52t^2+257t+352)/9\) |
| 4 | \((2t^3+33t^2+163t+192)/6\) |

All four are positive for every \(p\ge1\). Above the cutoff, put \(T=L(d-2,a-1)\), \(A=L(d,a)\), and \(R=L(e-1,k-1)/\binom{e-1}{k-1}\). The exact scaled gap is
\[
\frac{e(P_1-U)}{\binom ek}
=2T(e-2k)+2k(4T-A)R
-\sum_{i=0}^a\binom di(ei/d-k)_+.
\]
Here \(R\) is nonincreasing, \(A-4T=(p-1)\binom{d-2}{a-1}/a\ge0\), and the sum has slope at most \(L(d-1,a-1)\le2T\). Thus the gap cannot decrease past the cutoff. Every saturated table is bounded by one of the two neighboring products.

**Unsaturated tables.** By complementation take \(p\ge q\). For \(p\ge767\), the unsaturated score is at most \(64(p+1)^3<2\binom{p+8}{4}\le M\). For the remaining 293,761 pairs, the exact \((1,1)\) Newton budgets were
\[
(512);\quad(260,260);\quad(92,72,92);\quad(20,16,16,20).
\]
The mixed budgets \(72\) and \(16\) were independently reproduced by exhaustive searches over \(441\) and \(9\) ordered cap-clique pairs, respectively. The Newton bound left **486 pairs**. All 486 received integer conflict-clique covers of cost at most \(M\); no assumption about optimality at other slack-nine parameter pairs was needed.

**Replay of the upper certificates.** Number the self-compatible layers \((u,i,j)\), \(i+j\le3\), in lexicographic order, reading \(u\) as a nine-bit word with its first bit most significant. Join layers when either trace compatibility inequality fails, or when they share a trace and \(\max(i,i')+\max(j,j')>3\). Merge identical open neighborhoods, assigning zero-based IDs in first-occurrence order and summing the layer weights \(\binom pi\binom qj\). This gives **1,388 layers, 1,057 classes, and 108,801 conflict edges**.

For 485 pairs, process seeds in ascending `(degree, ID)` order. While the seed has positive residual weight, grow a conflict clique from it: among positive-residual common neighbors, take the least `(-original_weight, degree, ID)` until none remains. Price the clique at its minimum residual and subtract that price from every member. For the sole exception, \((p,q)=(2,2)\), use rank \(12\,\mathrm{ID}\bmod1061\) instead of ID in the seed order, and `(-original_weight, rank)` as the neighbor order. In every case, the clique prices covered every vertex weight **exactly**. A compatible table can collect weight from at most one vertex of each priced clique, so total price certifies the exclusion.

The closest replay bounds were **968 versus \(M=968\)** at \((2,2)\), **1,299 versus 1,300** at \((3,2)\), and **1,740 versus 1,760** at \((4,2)\). These are upper bounds, not claims that an unsaturated table attains them. The full deterministic cover transcript had SHA-256 `cbb63389de965931607fbef392d9b1f10cc30b2bf5f03051d5d63420dbaea8cc`.
