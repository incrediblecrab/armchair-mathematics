I know of **no pre-May-2026 counterexample**, or of a published computation settling any of these three families. The evidence described is consistent with the conjecture. Each family does have a classical exact rank or flat description that gives an independent check before trusting a root certificate.

**H1 — Veronese restrictions.** The full six-row matrix is a generator matrix of the order-two projective Reed–Muller code on \(\mathrm{PG}(2,5)\); retaining a mask is code puncturing. Relevant references are Sørensen, *Projective Reed–Muller codes* (1991), and Hirschfeld, *Projective Geometries over Finite Fields* (2nd ed., 1998). For a point set \(S\), let \(I_2(S)\) be the space of ternary quadratics over \(\mathbb F_5\) vanishing on \(S\). Then
\[
r(S)=6-\dim I_2(S),\qquad
\operatorname{cl}(S)=\{P\text{ in the mask}:Q(P)=0\text{ for every }Q\in I_2(S)\}.
\]
This checks the restricted flat lattice using **all** conics, not just pencil members. On a smooth conic the quadratic coordinates restrict to the complete space of binary quartics, so five distinct points give independent evaluations, as required for \(U_{5,6}\). There is also a rank check valid for **every** proposed mask: \(R-B\) retains four points on each component line. A quadratic vanishing there must contain both lines, so it is a scalar multiple of \(R\). Any retained non-base point of a smooth pencil member lies off \(R\), bringing the rank to six.

**H2 — Hinged rigidity matroids.** Laman (1970) gives the independence test. Lovász and Yemini, *On generic rigidity in the plane* (1982), give a complementary rank formula, written here for an edge set \(F\) as
\[
r(F)=\min_{F=F_1\sqcup\cdots\sqcup F_k}
       \sum_i \bigl(2|V(F_i)|-3\bigr),
\]
where the parts are nonempty and \(V(F_i)\) consists of their endpoints. This is an exact second oracle for the two degree-matched masks: it depends on **which endpoints occur together**, not just on degrees. For the full enumeration, the \((2,3)\)-pebble game of Lee and Streinu, *Pebble game algorithms and sparse graphs* (2008), implements sparsity independence without choosing coordinates. Greedily extracting an independent set gives each subset rank; testing each omitted edge for a rank increase then identifies the flats. The unbraced rank ten and single-brace rank eleven are controls, not evidence that different brace placements have the same flats.

**H3 — Successive nonprincipal extensions.** The direct source is Crapo, *Single-element extensions of matroids* (1965); Oxley, *Matroid Theory* (2nd ed., 2011), is a textbook reference. The first proposed cut works: two proper uniform flats containing different blocks have modular defect \(|F\cup G|-7\ge1\); two containing the same block intersect in the cut. For the second cut, modularity must instead be tested with the **once-extended** rank function. Crapo’s correspondence also gives a direct flat-list check on the 14-element subset computation. For each old flat \(F\) and new point \(e\):

- \(F\) is a new flat without \(e\) exactly when \(F\notin K\).
- \(F\cup\{e\}\) is a new flat exactly when \(F\in K\) **or** no upper cover of \(F\) belongs to \(K\).

The second clause matters for flag counts: simply appending \(e\) to cut members misses flats.

**Common polynomial check.** Björner’s EL-labeling of geometric lattices (1980) gives an independent flag-count route for all three tests. Order the atoms and label a cover by the least newly contained atom. The number of maximal chains with descent set exactly \(T\) is the flag \(h_T\), so the flag count at ranks \(S\) is \(f_S=\sum_{T\subseteq S}h_T\). This checks the inputs to the proposed gamma computation without repeating its selected-rank chain enumeration. For H3 there is also a quick exact screen: if \(G=a+bt+ct^2+dt^3\) has positive coefficients and only real roots, Newton’s inequalities require **both** \(b^2\ge3ac\) and \(c^2\ge3bd\). Either failure certifies a nonreal pair; passing both still calls for the cubic discriminant.
