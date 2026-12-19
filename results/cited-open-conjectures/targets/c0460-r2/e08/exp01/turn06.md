REPORT:

**No counterexample. The bridge graft is valid, and the all-direct core reduction gives a proof of \(R\ge \mathrm{rad}-1\) at every cycle rank and maximum degree.** The key certificate is that a minimal counterexample would require its core-edge degree defect to be both greater than and at most \(\Delta-3\). This does not rely on the earlier finite-rank screens.

**Exact graft check.** Across all connected graph-atlas graphs through order 7, there were 792 eligible bridge orientations, counting both orientations of a tie. Every graft preserved the radius; 725 preserved \(R\) and 67 strictly decreased it. All 13 orientations with two cyclic sides strictly decreased \(R\). The smallest decrease among those 13 was \((\sqrt6-\sqrt2)/2\): join two disjoint triangles by a path of length two and replace one triangle by a single edge rooted at its attachment vertex. The radius is 2 before and after, while \(R\) goes from \(1+\sqrt6\) to \(1+(\sqrt6+\sqrt2)/2\).

**1. Why the graft works in general.** Orient the bridge \(ab\) as in the hypothesis, with \(x=\mathrm{ecc}_A(a)\le y=\mathrm{ecc}_B(b)\). For \(w\in B\), its eccentricity is
\[
\max\{\mathrm{ecc}_B(w),\,\mathrm{dist}_B(w,b)+1+x\}.
\]
On the \(A\) side every eccentricity is at least \(y+1\), with equality at \(a\). Both facts survive the replacement, so the radius is unchanged.

For \(x\ge1\), let \(K\) be \(A\) with a new leaf at \(a\). The contribution of \(E(A)\cup\{ab\}\) to \(R(G)\) is exactly
\[
R(K)-\frac{1-1/\sqrt{d_b}}{\sqrt{d_A(a)+1}}.
\]
Only the new leaf edge needs correcting. Since \(\mathrm{diam}(K)\ge x+1\), Yang–Lu gives \(R(K)\ge (x+1)/2+\sqrt2-1=R(P_{x+2})\). The replacement uses this path and subtracts the same numerator divided by \(\sqrt2\), so it cannot increase \(R\). For \(x=0\) nothing changes. The graft strictly reduces the edge count unless \(A\) was already a path rooted at an end.

**2. Shape of an edge-minimal violation.** Suppose \(G\) violates the inequality and has as few edges as possible. Write \(r=\mathrm{rad}(G)\). Yang–Lu excludes \(r=\lceil\mathrm{diam}(G)/2\rceil\), in particular excluding trees. The 2-core \(C\) is bridgeless: a bridge of the 2-core has cycles on both sides, so grafting its shallower side gives a smaller violation. Every component outside \(C\) is a pendant path: at its attachment bridge the cyclic side cannot be shallower, and the tree side must already be a rooted path.

There is at most one such path per root. Indeed, take a longest arm of length \(L\) at a root \(v\). If the remainder has depth \(z\le L\) from \(v\), then the diameter is \(L+z\) and a midpoint on the arm realizes radius \(\lceil(L+z)/2\rceil\), already excluded. Thus some vertex outside all arms at \(v\) has depth greater than \(L\). Deleting the tip of a *different* arm now preserves all surviving eccentricities: for vertices outside the arms the longest arm dominates that tip, and for vertices on the arms the deep outside vertex dominates it. Deleting a leaf strictly reduces \(R\): at its neighbor of degree \(d\), the increase on the remaining edges is at most \((d-1)\alpha_d/\sqrt d<1/(2\sqrt d)\), where \(\alpha_d=\sqrt{d/(d-1)}-1\), while the removed weight is \(1/\sqrt d\).

Every core vertex has **actual degree at least 3**. Otherwise delete an edge from a degree-two core vertex to its lower-degree neighbor, of degree \(p\). This is a nonbridge deletion, so the radius cannot fall. Scale the weight change by \(\sqrt{2p}\): the removed weight is 1, and the increase at the degree-two end is at most \(\sqrt2-1\). At the other end the increase is at most \(\sqrt2-1\) if \(p=2\), and at most \((p-1+\sqrt2-1)\alpha_p\) otherwise, since at most one neighbor is a leaf. The total increase is less than 1: for \(p=3\) it is at most \(\sqrt3+\sqrt{3/2}-2\); for \(p\ge4\) it is less than \(1/2+7(\sqrt2-1)/6\). This contradicts minimality.

Finally, shortening an arm by one edge while leaving it nonempty saves at least \(1/2\) in \(R\). The saving is exactly \(1/2\) for length at least three, and for length two it is
\[
1/\sqrt2-(1-1/\sqrt2)/\sqrt{d_v}\ge 1/2.
\]
Removing two tips from one arm of length at least three lowers the radius by at most one: a center of the shortened graph can move one step toward the remaining tip if necessary. Removing one tip from each of two arms also lowers the radius by at most one. Either operation would therefore yield a smaller violation. All arms have length one, **except possibly one of length two**.

**3. The rank-free upper bound.** At core vertex \(i\), write \(c_i\) for core degree, \(b_i\in\{0,1\}\) for the arm mark, and \(d_i=c_i+b_i\). For each core edge set \(w_{ij}=1/\sqrt{d_i d_j}\); let \(W_i=\sum_{j\sim_C i}w_{ij}\), and let \(u_i\) be the incident arm-edge weight, zero if unmarked. Define
\[
\alpha_i=\alpha_{d_i},\qquad
\beta_i=\tfrac12-(d_i-1)\alpha_i
=\frac{1}{2(\sqrt{d_i}+\sqrt{d_i-1})^2}>\frac1{8d_i}.
\]

Every individual core-edge deletion strictly increases \(R\), by minimality and because it cannot lower \(r\). Let \(E>0\) be the sum of those increases. Deleting \(ij\) removes \(w_{ij}\) and increases the remaining weights at \(i\) by \(\alpha_i(W_i+u_i-w_{ij})\), and likewise at \(j\). Summing gives
\[
2E=-2\sum_i\beta_i(W_i+u_i)+\sum_i u_i
       -2\sum_{i:b_i=1}\alpha_iW_i.
\]

Let \(S\) be the roots of length-one arms. Removing all their leaves simultaneously saves \(F<1\) in \(R\): the radius falls by at most one, so a saving of at least one contradicts minimality. Directly from the edge weights,
\[
F=\sum_{i\in S}(u_i-\alpha_iW_i)
  -\sum_{ij\in E(C[S])}\alpha_i\alpha_j w_{ij}.
\]
The last sum is at most \(\sum_{i\in S}\alpha_iW_i\), since \(\alpha_i<1\). The one possible length-two arm contributes \(u_i\le1/\sqrt6\). Substitution into the deletion sum gives the decisive budget
\[
Q:=\sum_i\frac{W_i}{d_i}
 <8\sum_i\beta_iW_i
 \le 4(F+1/\sqrt6-2E)
 <4(1+1/\sqrt6)<6.
\]

For a core edge with degrees \(3\le p\le q\), put \(t=\sqrt{p/q}\). Its defect \((1/\sqrt p-1/\sqrt q)^2\) divided by its contribution \((1/p+1/q)/\sqrt{pq}\) to \(Q\) is \(qt(1-t)^2/(1+t^2)\). This is at most \((q-p)/6\), certified by the exact identity
\[
(1-t^2)(1+t^2)-6t(1-t)^2
=(1-t)\left(t^3+\frac{(14t-5)^2+3}{28}\right)\ge0.
\]
Consequently the total core defect satisfies
\[
D_C:=\sum_{ij\in E(C)}(1/\sqrt{d_i}-1/\sqrt{d_j})^2
\le (\Delta-3)Q/6\le\Delta-3.
\]
The polynomial certificate was also independently checked by integer squaring for all 130,305 pairs \(3\le p\le q\le512\).

**4. The radius forces the opposite bound.** Let \(h=|V(C)|\), \(g=\max c_i\), \(s=\sum b_i\), and let \(\ell\in\{0,1\}\) count length-two arms. Take a core spanning tree containing all \(g\) edges of a maximum core star, then append the arms. A path misses at least \(g-2\) star neighbors and uses at most two arms. The tree diameter is therefore at most \(h-g+1+\min(s,2)+\ell\). Taking its center gives
\[
2(r-1)\le h-g+\min(s,2)+\ell.
\]
Let \(R_0\) be the index with all arms trimmed to length one. Since \(R\ge R_0+\ell/2\), a violation requires
\[
h-2R_0>g-\min(s,2)\ge\Delta-3.
\]
But summing the trimmed edge weights exactly gives
\[
h-2R_0
=D_C+\sum_{i:b_i=1}\left(\frac1{d_i}-\frac2{\sqrt{d_i}}\right)
\le D_C\le\Delta-3.
\]
This contradiction excludes the edge-minimal violation, and hence any counterexample.
