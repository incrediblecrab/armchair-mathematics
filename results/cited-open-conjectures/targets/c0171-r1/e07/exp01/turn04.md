REPORT:

**The rooted-cap comparison holds.** The factor \(1/2\) for merged edges gives the claimed saving, and degree growth still follows after the ball reaches the entire cap. No counterexample to \(R\ge\mathrm{rad}\) emerged. This verifies the rooted-cap step, not the independent reductions in the research log.

Exact enumeration checked all **5,855** vertex-rooted connected atlas graphs through order seven with root degree \(k\ge2\) and height \(h\ge2\). The local folding estimate held in every case, with 221 equalities. There were 617 disconnected folds, including 477 with isolates. The closed-ball estimate held for all **19,088** balls, including all 5,855 saturated balls. The following certificates explain why these checks extend beyond the enumeration.

**First fold.** Let \(W\) be the weight of the nonroot edges, using degrees in the cap \(A\). Delete the root \(x\), double the remainder, and identify corresponding neighbors of \(x\), obtaining \(H\). For an original edge with endpoint multipliers \(a,b\), put \(q=1/2\) for a merged edge and \(q=1\) otherwise. Its saving in \(W-R(H)/2\), divided by its original weight, satisfies the exact identity
\[
1-qab=\tfrac12(1-qa^2)+\tfrac12(1-qb^2)+\tfrac q2(a-b)^2.
\]
At a root neighbor of degree \(D=1+b+c\), with \(b\) first-level and \(c\) second-level neighbors, the folded degree is \(F=b+2c\). For \(F>0\),
\[
c(1-D/F)+b(1-D/(2F))=(D-2)/2.
\]
Every coefficient on an incidence that actually exists is nonnegative: the two coefficients are \((c-1)/F\) and \((b+3c-1)/(2F)\), respectively. If \(F=0\), the actual saving is zero and the formal target is negative; no division by zero is needed.

Write \(M^2=\max_{v\in B_2(x)}d_v\) and \(s=\sum_{u\sim x}1/\sqrt{d_u}\). Bounding the opposite endpoint factor below by \(1/M\) and using Cauchy gives
\[
W-\tfrac12R(H)\ge
\frac1{4M}\sum_{u\sim x}\frac{d_u-2}{\sqrt{d_u}}
\ge\frac{k^2/s-2s}{4M}.
\]
The two copies of a height-\(h\) tip are exactly \(2(h-1)\) apart: a path must reach the shared first level, and the doubled geodesic attains that distance. Apply Yang–Lu **only to their component**. The other components have nonnegative weight, so \(R(H)/2\ge W_0=(h-2)/2+1/\sqrt2\). This proves the requested bound for \(W-W_0\); the nonnegative incidence savings also give \(W\ge W_0\).

**Closed ball, including saturation.** Put \(t=1/\sqrt2\), \(s_0=(k-1)/2+t\), and let \(\ell\) count the outside leaves. A broom-comparison violation requires
\[
0\le W-W_0<(s_0-s)/\sqrt{k+\ell}.
\]
Indeed, with \(z=\sqrt{\ell+1}\) and \(p=\sqrt{\ell+k}-z\), the slack in the root budget is exactly \((k-1)/2-(\ell+t)p/z=p[p/2+(1-t)/z]\ge0\). Thus \(s<s_0\) and \(R(A)<W_0+s_0/\sqrt{k}\).

Double \(A\) over its closed ball \(B_i(x)\), obtaining \(J_i\), and let \(I_i\) be the internal edge weight of the ball **using degrees in \(A\)**. Internal edges occur once, other edges twice, and degrees do not decrease. Hence \(R(J_i)\le2R(A)-I_i\). The tip copies are \(2(h-i)\) apart, so Yang–Lu gives
\[
I_i<i-1+2s_0/\sqrt{k}\qquad(0\le i\le h).
\]
At \(i=h\) the tips coincide, but \(J_h=A\) is still connected and Yang–Lu still gives \(R(J_h)\ge\sqrt2-1\). The strict ceiling therefore survives saturation.

**Exact growth certificate.** In the nontrivial case \(k,h,\ell\ge2\), put \(\lambda=(k+2)/4\). The first fold forces \(\max_{B_2}d_v\ge18\lambda\) in a violation. Indeed, if \(M^2\le17\) for \(k=2\), or \(M^2\le18\lambda\) for \(k\ge3\), take \(C=33/4\) or \(17/2\), respectively. Then \(4M/\sqrt{k+\ell}\le C\), and the root budget would imply
\[
Cs_0>k^2/s+(C-2)s\ge2k\sqrt{C-2}\ge5k>Cs_0.
\]
For \(k=2\), integrality gives the starting degree \(18\).

In a smallest violating cap, off-geodesic degrees are at least five: deleting a vertex of degree at most four does not increase \(R\), and the surviving root component retains the protected geodesic. Suppose \(v\in B_j\) has degree \(D\), put \(i=\min(j+2,h)\), and let \(M'^2=\max_{B_i}d_u\). **Every edge incident to a neighbor of \(v\) lies in \(B_i\), even when \(j\ge h\).** An edge with endpoint degree square roots \(a,b\le M'\) covers charges \(1/[a(M'+a)]\) and \(1/[b(M'+b)]\): after clearing denominators the slack numerator is \(M'^2+ab-a^2-b^2\ge0\). At most three neighbors lie on the geodesic, and at most one of those has degree one. Since \(1/\sqrt5<9/20\) and \(1+\sqrt2<49/20\), summing the charges at the neighbors and applying Cauchy gives
\[
I_i\ge \frac{D}{1+M'(9/20+11/(10D))}.
\]

For \(j\ge2\) the strict ceiling above is at most \(\sqrt\lambda(j+11/4)\). For \(k=2\) this uses \(1/\sqrt2<3/4\); for \(k\ge3\) it follows from \(2s_0<\sqrt{k(k+2)}\) and \(3/\sqrt{5/4}<11/4\). Thus a degree \(D\ge\lambda d\) in \(B_j\) forces
\[
\frac{M'}{\sqrt\lambda}>
\frac{d/(j+11/4)-1}{9/20+11/(10d)}.
\]

One polynomial certifies unbounded growth. Set \(j=2+2n\), \(d=n^2+10n+18\), and \(u=n+6\). The next floor is \(u^2-7\), whose square root is less than \(u-7/(2u)\). Multiplying
\[
\frac d{j+11/4}-1-
\left(\frac9{20}+\frac{11}{10d}\right)\left(u-\frac7{2u}\right)
\]
by \(40du(8n+19)\) gives exactly
\[
16n^5+330n^4+2652n^3+9765n^2+12866n+1720>0.
\]
The normalized degree floors therefore grow as \(18,29,42,57,74,93,\ldots\). Once \(j\ge h\), these are unbounded lower bounds on the maximum degree of the **same finite cap**, a contradiction. No unoccupied next layer is assumed.
