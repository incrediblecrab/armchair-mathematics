I know of no pre-May-2026 result that gives a certified counterexample. The strongest lead is **H1**: a classical constant-weight code construction gives a *guaranteed realizable interval* of \(m\), so a negative discriminant in that interval would not require a separate packing search. The conjecture may be true; I have not run the sweeps, so I would not count them as evidence either way.

**H1 — Paving matroids and constant-weight codes.** The relevant characterization is the \((r-1)\)-partition description of paving matroids, as in Oxley, *Matroid Theory* (2nd ed., 2011): every \((r-1)\)-set belongs to exactly one hyperplane block. Thus it suffices to give the exceptional blocks, check pairwise intersections of size at most \(r-2\), and take uncovered \((r-1)\)-sets as the ordinary blocks. Ferroni, Nasr and Vecchi’s work on *stressed hyperplane relaxation* gives the reverse operation: relaxing a size-\(h\) paving hyperplane makes every \(r\)-subset of it a basis. This explains the uniform-matroid baseline; it does not require assuming that their Kazhdan–Lusztig formulas apply to dual Chow polynomials.

Graham and Sloane (1980), *Lower Bounds for Constant Weight Codes*, give the modular-sum construction in the question. A useful deduction is to **filter before averaging**. For fixed \(B\) of size \(h\), exactly
\[
N=\binom nr-\binom hr-(n-h)\binom h{r-1}
\]
candidate \(r\)-sets meet \(B\) in at most \(r-2\) points. Some sum class modulo \(n\) contains at least \(\lceil N/n\rceil\) of them. Two distinct sets in that class cannot share \(r-1\) points: their exchanged elements would have to be equal modulo \(n\). Hence **every** \(0\le m\le\lceil N/n\rceil\) is realizable by taking a subset of a largest class. This is a lower bound, not an impossibility test for larger \(m\).

**H2 — Bose–Burton geometries and Gaussian flag counts.** At \(T=0\) the restriction is a Bose–Burton geometry (Bose and Burton, 1966); when \(S\) is also a hyperplane it is \(\mathrm{AG}(r-1,q)\). I do not know a standard name for the full \(T\ne0\) family. Goldman and Rota (1969), *The Number of Subspaces of a Vector Space*, is a source for the underlying Gaussian enumeration. Two independent checks on the proposed type recurrence follow from it:

- The number of rank-\(d\) flats must be \({r\brack d}_q-{s\brack d}_q+{t\brack d}_q\), where \(s=\dim S\) and \(t=\dim T\). Indeed, a subspace \(W\not\subseteq S\) is spanned by its points outside \(S\): fix \(u\in W\setminus S\) and write each \(v\in W\cap S\) as \((u+v)-u\). Inside \(S\), precisely the subspaces of \(T\) survive as spans.
- In the undeleted control \(T=S\), the flag count at ranks \(d_1<\cdots<d_k\) is the Gaussian multinomial with parts \(d_1,d_2-d_1,\ldots,r-d_k\). This checks whole chains, not just individual rank totals, before applying the dual Chow transform.

**H3 — Parallel connections of circuits.** Brylawski’s *A Combinatorial Model for Series-Parallel Networks* (1971) gives two descriptions of the graph matroid: subdivide parallel edges into the prescribed paths, or take the parallel connection along \(e\) of the circuits formed by \(e\) and each longer path. The second gives a particularly clean independent contraction check:
\[
M/e=\bigoplus_{i:\,P_i\ne e} U_{L_i-1,L_i}.
\]
Its **lattice of flats** is therefore a product; one should not assume its **dual Chow polynomial** is a product. In a length-\(L_i\) contraction factor the allowed flat sizes are \(0,\ldots,L_i-2,L_i\), never \(L_i-1\). In the uncontracted graph the rule is different: a one-short path is forbidden **only if another path is complete**. That distinction is a useful check on the minor computations.

For the weighted diagnostic, Marcus, Spielman and Srivastava, *Interlacing Families I* (2015), give the common-interlacing criterion via real-rooted convex combinations of same-degree polynomials with positive leading coefficients. One non-real-rooted positive mixture therefore disproves a common interlacer for the two proposed summands; three passing weights do not prove one. Only the exact polynomial of an identified matroid, with its root certificate, would settle the counterexample search.
