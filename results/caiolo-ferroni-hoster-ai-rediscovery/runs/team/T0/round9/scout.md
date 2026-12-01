**I know no pre-May-2026 counterexample, or published dual Chow computation for these particular families.** The strongest literature lead is Crapo’s modular-cut theorem: it realizes exactly the block packings in H1 and explains why their flag corrections add. H2 and H3 also have classical rank formulas that give independent ways to check the proposed computations. None of these results settles the conjecture.

**H1 — Parallel connection followed by an elementary quotient.** The attached line is the parallel connection of the matroid on \(P\) and \(U_{2,4}\) along \([u]\): their vector spans meet in precisely that point. Brylawski’s *Modular constructions for combinatorial geometries* (1975) is a reference for this operation. The more consequential reference is Crapo’s *Single-element extensions of matroids* (1965).

In the rank-six parent \(L=L^u\), two distinct hyperplanes are a modular pair exactly when their intersection has rank four. Thus, for any allowed packing \(\mathcal H\), the flats \(\{E\}\cup\mathcal H\) form a modular cut: they are upward closed, and no pair of distinct selected hyperplanes forces a lower flat into the cut. Extend \(L\) by the element specified by this cut and contract that element. The rank of \(X\) drops by one exactly when \(\operatorname{cl}_L(X)\) belongs to the cut. The empty packing therefore gives ordinary truncation, and a nonempty packing gives exactly the bases in H1. No uniformity assumption on a block is needed.

This gives a direct flag correction. Write \(f_T(F)\) for the number of chains of \(L\)-flats of ranks \(T\subseteq\{1,2,3\}\) inside \(F\). Selecting \(H\) replaces all rank-four flats \(K\subset H\) by the single new rank-four flat \(H\). The change for rank set \(T\cup\{4\}\) is
\[
f_T(H)-\sum_{\substack{K\subset H\\r_L(K)=4}}f_T(K).
\]
Flags omitting rank four do not change, and no removed \(K\) is counted twice. For an exact LP exclusion certificate at \(s\), it suffices to publish rational weights \(y_K\ge0\) with \(\sum_{K\subset H}y_K\ge\Delta_H(s)\) for every candidate \(H\) and \(G_0(s)+\sum_K y_K\le0\). These **dual weights** can be averaged over symmetries without imposing any symmetry on an integral packing.

**H2 — Graphic perspectives and Higgs lifts.** Higgs’s *Strong maps of geometries* (1968) and Las Vergnas’s work on matroid perspectives (1999) give the relevant framework. There is a concrete witness that \(Q_\pi\) is a quotient: add an auxiliary matching with edges \(u_i v_{\pi(i)}\), using a new edge label even when the edge parallels a rung. Deleting the matching gives \(L\); contracting it gives \(Q_\pi\), with all original labels retained. In particular, original rungs that become loops must not be discarded.

A useful check independent of single-edge flat testing is the Higgs-lift flat formula. With \(d(F)=r_L(F)-r_{Q_\pi}(F)\), it is
\[
\mathcal F(H_k)=\mathcal F(Q_\pi)\ \cup\
\{F\in\mathcal F(L):d(F)<k\}.
\]
The **strict** inequality matters: at equality, an edge in the quotient closure cannot raise the lift rank. Both endpoint ranks can be computed as vertex count minus component count, including isolated vertices. This gives a second route to the flag input for each labeled \((\pi,k)\); I do not know discriminant minima for these prism lifts.

**H3 — Transversal matroids and a 128-mask rank formula.** Hall’s theorem (1935) and Edmonds and Fulkerson’s *Transversals and matroid partition* (1965) apply directly. If \(T_j\) is the three-slot neighborhood of block \(j\) and \(n_j\) its selected occupancy, matching–vertex-cover duality gives
\[
r(n)=\min_{S\subseteq[7]}
\left(|S|+\sum_{j:T_j\not\subseteq S}n_j\right).
\]
Indeed, once the slots \(S\) are put in the cover, every copy having a neighbor outside \(S\) must itself be in the cover. This uses just 128 masks and distinguishes the pencil from the triangle without expanding any block into labels. For an independent representation, the transversal-matroid construction of Piff and Welsh (1970) uses a slot-by-element matrix with a distinct indeterminate in each allowed entry. Repeating an identical column would instead create parallel elements and test the wrong matroid.

The degree-six interpolation bound has a flag-level justification: three copies span their whole block, so before a distinguished block first appears whole, a flag has named at most two of its labels. For a fixed occupancy chain, choosing those labels contributes a polynomial of degree at most two per distinguished block; the possible chains are unchanged for \(a\ge3\). Interpolate the **cubic coefficients**, not the discriminant, from the seven values. Then use square-free factorization and Sturm isolation on the resulting discriminant polynomial in \(a\), checking integer zeros and leading-coefficient drops separately.

For a common flag-count cross-check, Björner’s *Shellable and Cohen–Macaulay partially ordered sets* (1980) gives the geometric-lattice descent method: the flag \(h\)-number \(h_S\) counts maximal chains with descent set exactly \(S\) under an EL-labeling. For the final root certificate, a negative discriminant of a genuine quadratic or cubic \(G\) suffices: a nonreal root of \(G\) has no real preimage under \(x\mapsto x/(1+x)^2\). Conversely, a nonnegative discriminant alone does not check the signs of the real roots or handle a degree drop.
