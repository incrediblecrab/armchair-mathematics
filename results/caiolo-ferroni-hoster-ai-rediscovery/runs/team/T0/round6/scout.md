I don’t know of a pre-May-2026 result that settles the conjecture, or of a certified counterexample. The exact evidence described in the question favors real-rootedness. The most useful literature leads are **projective restrictions and flag enumeration for H1, Crapo’s erection criterion for H2, and the Crapo–Schmitt free product for H3**. Each gives a way to check the proposed computation independently.

**H1 — Projective restrictions and a smaller matched search.** The relevant classical construction is restriction of \(PG(4,q)\) to a point set; standard references are Hirschfeld, *Projective Geometries over Finite Fields* (2nd ed., 1998), and Oxley, *Matroid Theory* (2nd ed., 2011). I don’t know a published result for this particular fiber mask. The thin lines have ambient points at infinity \([1:b:0:0:0]\) in the varying case and \([1:0:0:0:0]\) in the control. These are **not** columns of the restriction: their coincidence is the geometric mechanism to test, not an incidence to count directly. An ambient vector subspace \(U\) represents a flat exactly once if one retains it precisely when \(U=\operatorname{span}(D\cap U)\), with \(D\) the surviving columns.

There is an exact symmetry reduction in **both** arms. For \(u\in\mathbb F_q^\times\), the diagonal map with entries \((u^3,u^4,1,u,u^2)\) sends \((b,c,z)\) to \((ub,u^2c,u^3z)\). Both \(bz\) and \(c^2\) scale by \(u^4\), the condition \(c=b^2\) is preserved, and the distinguished column is fixed projectively. Thus masks \(S\) and \(uS\) give isomorphic restrictions within each arm: only **3 matched pairs for \(q=3\)** and **6 for \(q=5\)** are needed. For an independent flag check, Björner’s EL-labeling of geometric lattices (1980) gives the rank-selected flag \(h\)-numbers by counting maximal chains with prescribed descent sets. That checks more than the numbers of flats at each rank, which need not detect the change of direction.

**H2 — Erections, not size-only hyperplane corrections.** Crapo, *Erecting geometries* (1970), gives the applicable criterion; Knuth, *Random matroids* (1975), gives a constructive approach to erections. Apply Crapo to the **rank-four truncation** of the parent. Each proposed hyperplane spans the truncation and is closed under taking closures of subsets of rank at most three, because it is a parent flat. Every basis of the truncation spans a unique parent rank-four flat, and the packing constraints give that flat exactly one owner. This verifies the erection hypotheses without assuming that either kind of seven-point block is uniform.

The two seven-point examples already show why to cache **interval flag data**. In the parent, their lower intervals have rank-generating polynomials \((1+3t+t^2)^2(1+t)\) and \((1+4t+t^2)(1+t)^3\), respectively, by the direct-product description of flats. Both absorb **seven** parent rank-four flats, but the new hyperplanes contain **17 versus 16** rank-two flats. For each rank-selected flag count involving rank four, the block correction is the count of lower flags under the new hyperplane minus the sum of those counts under its absorbed hyperplanes. No flag uses two hyperplanes, so these corrections add.

The proposed LP also gives a short, independently checkable **all-packings certificate**. Write \(G_0\) for the empty-packing polynomial and \(\Delta_H\) for a block correction. At rational \(s<0\), it suffices to publish rational weights \(w_F\ge0\) on parent rank-four flats satisfying
\[
\sum_{F\subseteq H}w_F\ \ge\ \Delta_H(s)\quad\text{for every candidate }H,
\qquad G_0(s)+\sum_F w_F<0.
\]
Summing over a packing charges each \(F\) at most once. Thus every packed quadratic is negative at the same \(s\); with positive constant and leading coefficients, it has a negative root on each side of \(s\). The weights can be averaged over parent automorphisms, so one weight per flat orbit suffices. Failure to find such a common cut would **not** disprove real-rootedness.

**H3 — A direct flat description for the ordered free product.** Crapo and Schmitt, *The free product of matroids* (2005), is the primary reference. Their rank formula rewrites as
\[
r(X\cup Y)=\min\{r_P(X)+|Y|,\ r(P)+r_Q(Y)\}.
\]
It gives a useful independent flat enumerator: the flats are exactly
\[
\begin{aligned}
&X\cup Y,\quad X\text{ a flat of }P,\quad |Y|-r_Q(Y)<r(P)-r_P(X);\\
&E(P)\cup Y,\quad Y\text{ a flat of }Q.
\end{aligned}
\]
The **strict** inequality matters. Below the threshold, any missing right element raises rank, and a missing left element raises rank exactly when it is outside \(\operatorname{cl}_P(X)\). At or above the threshold, no missing left element raises rank, so a flat must contain the entire left ground set. This checks both orders without repeating the same subset-table algorithm. For the deletions, \(K_{3,3}\) has one edge orbit; the triangular prism has two, a triangle edge and a matching edge. Free-product duality reverses order **and dualizes the factors**; it does not justify skipping the reversed run.

For a quartic \(G\), use the classical Sturm sequence on \(G/\gcd(G,G')\). With \(G(0)>0\) and nonnegative coefficients, a distinct-negative-root count below the square-free degree certifies a nonreal pair, even when the quartic discriminant is positive. For the convex-combination test, the relevant literature is common interlacing; see Marcus, Spielman and Srivastava, *Interlacing Families I* (2015). Here the certificate needs only arithmetic: three increasing negative rational cuts with signs \(-,+,-\) for **both** quartics preserve those signs in every convex combination. Together with positivity at \(-\infty\) and at zero, they isolate four negative roots.

For either rank, keep the certificate attached to the right polynomial: a negative quadratic discriminant in H1 or H2 is the discriminant of **\(G\)**, not necessarily of \(H^*\). It is decisive because a nonreal root \(t\) of \(G\) has no real preimage under \(t=x/(1+x)^2\); solving \(t(1+x)^2=x\) supplies nonreal zeros of the reported \(H^*\).
