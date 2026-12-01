I know of no pre-May-2026 result that supplies a counterexample. **I would run H1 first, then H2.** H1 has a checkable 172-orbit reduction. H2 offers the strongest conclusion from a passing search: the line histogram determines the polynomial exactly, so even nonrepresentable matroids are covered. I have not run the root tests; the conjecture may be true.

**H1 — Modular gluing and an independent orbit count.** Before the edits, the binary matroid is Brylawski’s **generalized parallel connection** of two copies of \(PG(4,2)\) along their common modular flat \(PG(2,2)\) (*Modular Constructions for Combinatorial Geometries*, 1975). The order matters: form the connection on the full shared plane, then delete \(D\) and take the indicated crossing points in the ambient \(PG(6,2)\). No modularity assumption on the edited restriction is needed.

The stated **172** can be checked without constructing any flats. Identify the crossing coset with \(W\) by subtracting \(e_1+e_6\). The same \(g\in GL(3,2)\) acts on both masks, but a translation \(t\in W\) acts **only on \(A\)**: the ambient shear \(e_1\mapsto e_1+t\) fixes \(W\) pointwise and preserves both original summands. Thus Burnside’s count is
\[
\frac1{8\cdot168}\sum_{g,t}
2^{c(g\,|\,W-\{0\})+c(w\mapsto gw+t\,|\,W)}=172,
\]
where \(c\) counts permutation cycles. This is a sufficient symmetry group; one need not prove that different orbits give nonisomorphic matroids. For an independent polynomial check, Björner’s EL-labelling of geometric lattices (1980) gives the flag \(h\)-numbers from descent sets of maximal chains. That provides a different route to the flag data than the interval recurrence.

**H2 — The rank-sequence reduction is exact.** The relevant sources are Derksen’s \(\mathcal G\)-invariant (2009) and Bonin–Kung, *The \(\mathcal G\)-Invariant and Catenary Data of a Matroid* (2018). Together they give the bridge from permutation rank-sequence multiplicities to flag data. Apply duality to the **rank words** by reversing and complementing them; do not replace \(L(N^*)\) by \(L(N)^{\mathrm{op}}\).

There is a direct formula worth using as a check on the single-line computation. Include the two-point lines in \(b_h\). The number of permutations of \(N\) whose third rank jump is at position \(k\) is
\[
(n-k)!\sum_{h\ge k-1} b_h\,(h)_{k-1}(n-h),\qquad 3\le k\le n,
\]
where \((h)_j\) is a falling factorial. The first two points determine a unique line; the first \(k-1\) must lie on it and the \(k\)-th must leave it. This accounts for every rank word, not just the delayed ones. Eliminating \(b_2\) by pair counting gives exactly the proposed uniform-baseline-plus-corrections formula. Independently, the single-line model \(N_h\) is the rank-three truncation of \(U_{2,h}\oplus U_{n-h,n-h}\), so its dual ranks can be computed without any flag-invariant machinery.

For a failing histogram, the realization problem is a **pair packing**, not a field-representation problem: choose the long blocks with pairwise intersection at most one, then fill uncovered pairs with two-point lines. This gives a simple rank-three matroid in the stated range. For a passing search there is a possible shortcut: at fixed \(n\), \(G(t)\) at each rational cut is affine in the histogram. If common cuts emerge, exact extrema over the relaxed histogram polytope can certify the required strict signs for the whole family. Failure of that stronger test is not a counterexample.

**H3 — A graphic witness for the quotient, and a second flat test.** This is the classical **Higgs lift** (Higgs, 1968; see also Oxley, *Matroid Theory*, 2nd ed., 2011). Add six *labelled* matching edges \(P=\{v_j u_{\pi(j)}\}\) to the upstairs graph, retaining a distinct parallel copy whenever a matching edge duplicates a rung. Deleting \(P\) gives \(L\); contracting \(P\) gives \(Q_\pi\) on the same 15 original edge labels. This proves the quotient relation for every \(\pi\), including those producing loops. Do not simplify the quotient before comparing subset ranks.

The lift rank formula gives an independent check on the single-edge flat extractor:
\[
\mathcal F(H_i)=\mathcal F(Q_\pi)\ \cup\
\{F\in\mathcal F(L):r_L(F)-r_{Q_\pi}(F)<i\}.
\]
The **strict** inequality matters: at equality an outside edge must raise the quotient rank as well. For genuine symmetry reductions, swapping the two rails sends \(\pi\) to \(\pi^{-1}\), and simultaneous dihedral relabelling preserving \(\{0,2,4\}\) conjugates \(\pi\). Loop and adjacency counts are useful pilot strata, but are not isomorphism certificates.

**Exact root criterion for all three searches.** Since \(G(0)=1\), it suffices to check that every distinct root \(t\) of \(G\) is negative: its preimages satisfy \(tx^2+(2t-1)x+t=0\), giving two negative reciprocal roots for \(t<0\); the remaining factor of \(H^*\) contributes only \(-1\). Thus a Sturm count on \((-\infty,0)\) for \(G/\gcd(G,G')\), compared with its degree, handles repeated roots and degree drops. For H1 specifically, record the **positive cubic leading coefficient** alongside \(G(-1)>0\) and \(G(-1/10)<0\). With \(G(0)=1\), these signs put one root in each of \((-\infty,-1)\), \((-1,-1/10)\), and \((-1/10,0)\): an exact common-separator certificate, stronger than 172 nonnegative discriminants.
