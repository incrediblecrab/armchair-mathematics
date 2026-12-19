REPORT:

**No counterexample exists at \(b=n-2\,\mathrm{rad}=5\), using the logged exclusions through \(b=4\) and the two-leaf filter.** The bridge reduction works. An exact degree-pair calculation then rules out every remaining deletion-minimal candidate, with no cutoff on core order. A counterexample to the general statement would need \(b\ge6\).

For the bridge \(ab\), orient the sides so \(h=\mathrm{ecc}_A(a)\le k=\mathrm{ecc}_B(b)\). Replacing \(A\) by an endpoint-rooted path of length \(h\) preserves the radius: every eccentricity in \(B\) is unchanged, and the minimum eccentricity on the replaced side is \(k+1\), attained at \(a\), both before and after. The order strictly drops: if \(|A|=h+1\), a geodesic from \(a\) already uses every vertex and cannot have a chord. The result is not a path because \(B\) was not an endpoint-rooted path.

Append a two-edge tail at \(a\) for the comparison. The augmented graph is simple and connected, and its tip is distance \(h+2\) from a farthest vertex of \(A\). Yang–Lu therefore gives \(R\ge h/2+\sqrt2\), exactly the augmented replacement path’s index. Returning to the actual bridge adds
\[
(2^{-1/2}-d_a^{-1/2})(2^{-1/2}-d_b^{-1/2})\ge0
\]
to the old-minus-new index difference. Thus replacement cannot increase \(R\).

**Exact deletion certificate.** Choose a counterexample with \(b\le5\) minimizing \((n,m)\) lexicographically. It must have \(b=5\), a bridgeless cyclic core \(C\), at most two tails, and \(\Delta\le7\). Put \(D=\sum_{e\in E(C)}[R(G)-R(G-e)]\). Every summand must be nonpositive: deleting a core edge preserves connectivity, cannot lower radius, and at odd order cannot produce an excluded even path.

Write \(a_d=\sqrt{d/(d-1)}-1\) and \(\alpha_d=\tfrac12-(d-1)a_d\). At a core vertex of degree \(d\), let \(c,t\) count incident core and tail edges, and \(U,V\) be their respective weight sums. Its contribution to \(D\) is exactly \(\alpha_dU-a_d(cV-tU)\). For all 21 unordered core degree pairs \(2\le d\le e\le7\), exact radical comparison gave
\[
(d+e)/\sqrt{de}-2<4(\alpha_d+\alpha_e).
\]
Multiplying by the edge weight and summing bounds the core part of \(S=n-2R\). Each tail’s squared differences sum to at most \((1-d^{-1/2})^2\), since reciprocal square roots increase along the tail. Using \(U\ge c/\sqrt{7d}\) and \(V\le t/\sqrt d\), the allowance per tail, including its deletion correction, is at most
\[
\max_{3\le d\le7}\left[(1-d^{-1/2})^2+
4a_d(d-1)d^{-1/2}(1-7^{-1/2})\right]<\frac{17}{20},
\]
checked exactly, with maximum at \(d=7\). Hence **\(S<4D+17/10\le17/10<5\)**, contradicting the necessary failure condition \(S>5\).

As a concrete BFS check, among bridgeless cores through order seven, the stated filters left 117 one-tail and 5,260 two-tail placements with \(b=5\). Every one had an \(R\)-lowering core deletion. The largest \(S\) in that census was \((61-10\sqrt{14}-4\sqrt7)/7\): two adjacent hubs share five degree-two neighbors and each has one leaf, giving radius \(2\). The bridge hypothesis is therefore useful as a reduction, but it yields no counterexample at \(b=5\); the unrestricted conjecture remains open.
