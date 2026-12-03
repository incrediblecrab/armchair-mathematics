REPORT:

**No counterexample exists in the specified \(A_7\) bridge seed for any nonnegative powers \((a,b,c,d)\).** Every full coordinate slice has interval support and is log-concave, hence unimodal. This rules out the proposed family as a source of failure in this seed; it does not settle seed independence in general.

**Exact computation.** Direct Ptolemy multiplication for all 210 power tuples of total degree at most 6 gave 124,147 Laurent coefficients in 89,385 nonempty \(p_{05}\)-slices. All 4,551 interior midpoint comparisons passed. The minimum ratio \(C^2/(LR)\) was exactly \(4\), attained by \((3,6,3)\) at powers \((3,1,1,1)\). Independently, 36,576 values of \(D(k)\) agreed exactly with the avoidance count. As a reproducible mixed example, for powers \((3,2,4,1)\), fixing the exponents of \((02,24,04,57,79,59)\) at \((1,-2,-3,2,1,-3)\) gives the full row
\[
(32160,\ 85920,\ 40824,\ 4620,\ 60)
\]
at \(p_{05}\)-exponents \(-5,-4,-3,-2,-1\), zero elsewhere.

**Why the result extends to arbitrary powers.** In the question’s notation, the full \(p_{05}\)-row is \(H_qD(b+c-x-y+q)\), up to a shift of the index. The off-\(p_{05}\) exponents determine \(x,y,u,v,w\) uniquely, so this is not a subtotal. The factor \(H\) is the convolution of the two interval-supported log-concave sequences \(\binom ai\binom c{x-i}\) and \(\binom dj\binom b{y-j}\). It remains to control \(D\).

Put \(t=\min(l,r)\). Mark \(u,v\) slots in the two pools. Each merged pair loses exactly one available \(W\)-slot unless both its slots are marked; when both are empty, designate the left slot as the loss. Choose \(w\) of the original \(h=l+r-u-v\) empty slots uniformly, and let \(F\) count the designated losses chosen among all \(t\) pairs. The pairs are exchangeable. Thus, whenever \(D(0)>0\),
\[
\sum_{k=0}^{t}\binom tk\frac{D(k)}{D(0)}s^k
=\mathbb E(1+s)^{t-F}.
\]
Indeed, \(D(k)/D(0)\) is the probability that the first \(k\) pairs avoid all chosen losses. If \(D(0)=0\), merging cannot create slots and the whole sequence vanishes.

The polynomial on the right is real-rooted. To see this using only Rolle’s theorem, let \(G_n(s)\) be the generating polynomial of a random mark count on \(n\) slots. Discarding one uniform slot gives \(G_{n-1}=G_n+(1-s)G_n'/n\). Hence for \(R_n(x)=x^nG_n(1+1/x)\), we have \(R_{n-1}=R_n'/n\): uniform sampling without replacement preserves real-rootedness. Now assume \(l\le r\), swapping pools otherwise. The doubly marked count \(J\) is obtained by sampling \(v\) slots from \(r\) with exactly \(u\) marked, so its generating polynomial is real-rooted. Reversal gives the same for \(t-J\), the number of designated losses. Sampling \(w\) of the \(h\) empty slots then gives real-rootedness for \(F\); reversal and translation give it for \(\mathbb E(1+s)^{t-F}\).

Newton’s inequalities therefore give \(D(k)^2\ge D(k-1)D(k+1)\), and avoidance gives initial-interval support. Multiplying by \(H_q\) preserves both properties. Every other coordinate slice is empty or a singleton because the difference of the two arm-exponent sums is fixed.

The bound is sharp as an infimum: for \(M=p_{19}^{2m}p_{37}^{2m}\), fix the same six off-\(p_{05}\) exponents at \((0,-2m,-2m,2m,0,-2m)\). The coefficient at \(p_{05}\)-exponent \(q-4m\) is exactly \(\binom{2m}{q}^{2}\) for \(0\le q\le 2m\), zero elsewhere. Its central ratio is \((1+1/m)^4\), approaching \(1\) strictly from above.
