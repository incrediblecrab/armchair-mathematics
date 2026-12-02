I don’t know an explicit counterexample from the literature. Three classical techniques fit the proposed searches; the first gives an exact exchange criterion, and the third gives an independent check on every inflation weight.

1. **Ear-star exchange: Hilton–Milner, majority families, and Hall’s theorem.** The Hilton–Milner construction keeps the members of a star that meet one exceptional outsider and adds that outsider. For several outsiders, “at least two of three fixed chords” is the first nonstar Frankl majority family: any two outsiders share a chord of the triple. Consequently, if \(\nu\) is the maximum matching size in your disjointness graph between \(R\) and \(S\), the largest family obtainable by exchange from this pool has size exactly
   \[
   |S|+\max_{X\subseteq R}(|X|-|N(X)|)=|S|+|R|-\nu.
   \]
   This is Hall deficiency, not an analogy with a uniform-set bound. From unmatched vertices of \(R\), follow alternating paths; the reached vertices on the two sides give \(X\) and its exact \(N(X)\). A failed saturation therefore supplies the requested certificate directly.

2. **Ear masks: Talbot’s theorem on separated sets.** Talbot (2003) proved a star bound for intersecting families of fixed-size separated subsets of a cycle. These are precisely the possible *positions* of \(r\) mutually compatible ears: no two centers are consecutive. The result is a useful unweighted layer check, but it does not bound your objective: exact-mask weights can depend on the gaps, not just on \(r\). For an independent check on the Möbius weights, delete \(A\) and its cyclic neighbors from the cycle. If \(p_j\) counts independent \(j\)-sets in the remaining paths, then
   \[
   w(A)=\sum_j(-1)^j p_j C_{n-|A|-j-2}.
   \]
   This groups the inversion by the number of additional ears. For the selection step, classical Bron–Kerbosch maximal-clique enumeration on the mask-overlap graph suffices: adding a positive-weight mask to a clique preserves both intersection and any distance-two witnesses already present.

3. **Vertex inflation: Catalan’s ballot numbers.** The filling count for a base triangulation of degree \(d\), including boundary neighbors, has the closed form
   \[
   W(d,b)=[z^{b-1}]C(z)^d
   =\frac{d}{2(b-1)+d}\binom{2(b-1)+d}{b-1},
   \qquad C(z)=1+zC(z)^2.
   \]
   To see why it applies here, split the vertex once and mark the block endpoint to be split next. The two copies share exactly one of the \(d\) ordered neighbors. Across those choices the marked endpoint has degrees \(2,\ldots,d+1\), once each. Contracting the split edge reverses this uniquely. Thus \(W(d,1)=1\) and \(W(d,b+1)=\sum_{j=2}^{d+1}W(j,b)\), which the coefficient formula satisfies. In particular \(W(d,2)=d\), and summing \(W(d(U),b)\) over all base triangulations must give \(C_{m+b-3}\) **before** discarding the empty retained mask.

None of these results by itself decides Kalai’s conjecture; in particular, Talbot’s unweighted theorem is not a negative certificate for the ear-mask search.
