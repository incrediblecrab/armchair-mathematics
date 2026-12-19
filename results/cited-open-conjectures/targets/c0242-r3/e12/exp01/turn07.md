REPORT:

**The confinement hypothesis succeeds at \(n=8280\): \(\Delta(8280)\le 3\).** After complement normalization, the prime joins confined every profile satisfying the four vanishing moments to 677 reflection pairs. An exact leading-layer bound excluded every nonempty support among those pairs. No reflection symmetry was assumed.

The joins used the four columns entries \((-1)^{k-t}\binom{8277}{k-t}\bmod p\), \(t=0,1,2,3\), with out-of-range coefficients zero. At \(p=8243\), matching all \(2^{11}\) assignments per side gave only the empty assignment; at \(8237\), all \(2^6\) per side again gave only the empty assignment. Later joins required retaining nonzero matches: \(3989\) admitted 65 assignments, of which only the empty one extended through \(7963\); \(3889\) admitted 1,327, of which four extended through \(7759\); and \(6917\) admitted 570, of which only the empty one extended through \(6911\). The final possible support was
\[
[2309,2985]\ \cup\ [5295,5971].
\]

For the exact exclusion, let \(t\) be the largest occupied folded index \(\min(k,8280-k)\), and use the quadratic test
\[
P_t(k)=(8280-2k)^2-(8280-2t+4)^2.
\]
At least one bit at the leading pair is occupied. Since \(8280\) is even, both members contribute with the same sign. Only pairs at \(t-j\) with \(j=1\) or even \(j\ge4\) can oppose them. Let \(R_t\) be the sum of those opposing absolute weights, allowing **both** bits at every such pair in the support interval, divided by the weight of **one** leading bit. Exact binomial arithmetic over all 677 choices gave
\[
\left\lfloor10^9\max_t R_t\right\rfloor=994692385,
\qquad \text{maximum at }t=2985.
\]
Thus even the largest possible opposition is strictly smaller than one leading contribution. The pairing with \(P_t\) cannot vanish, whereas \(M_0=M_1=M_2=M_3=0\) requires it to vanish. This rules out a counterexample at \(8280\), not at all dimensions.
