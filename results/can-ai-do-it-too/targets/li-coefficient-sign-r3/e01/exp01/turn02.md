REPORT:

**The spider \(S(15,12,2,1)\) refutes both Problem 4.9 and the leaf-neighbor assertion in Problem 4.6.** Identify one endpoint of four paths of edge lengths \(15,12,2,1\) to form a hub. The resulting tree has 31 vertices. Its hub is the only degree-four vertex and is adjacent to exactly one leaf.

**CPET certificate.** The search found an edge-cut witness for each of the \(p(31)=6{,}842\) integer partitions of 31. Decoding each witness into component sizes reproduced its requested type; none were missing.

A compact way to reproduce the certificate is to set \(P_0=1\) and compute
\[
P_L=1+\sum_{j=1}^{L}x_jP_{L-j}.
\]
The term \(1\) means no cut on the leg; otherwise the first cut from its tip detaches \(j\) vertices. Multiply \(P_{15}P_{12}P_2P_1\). For each monomial \(\prod_i x_i^{a_i}\), append the hub component by multiplying it by \(x_{31-\sum_i i a_i}\), then collect like terms. The resulting support has **6,842** monomials, and each monomial’s coefficient counts the cuts of that type.

**Coefficient certificate.** Let \(H_f\) be the sum, over all \(f\)-edge cuts with exactly one odd component of size \(h\ge3\), of that size \(h\), counting each cut separately. The independent edge-cut computation gave, in order \(f=0,\ldots,14\),
\[
(31,432,2790,11068,30129,59532,88044,99000,85041,55528,27126,9612,2335,348,24).
\]
Since \(31=3+2\cdot14\), Theorem 4.1 gives
\[
[e_{(3,2^{14})}]X_{S(15,12,2,1)}
=\sum_{f=0}^{14}(-2)^f H_f
=\boxed{7},
\]
rather than a negative number.

Of the 18 tested spiders with even \(B=6,\ldots,16\) and \(A-B\in\{3,5,7\}\), this was the only CPET member. All had positive coefficients: \(7,11,15\), respectively, for the three differences.
