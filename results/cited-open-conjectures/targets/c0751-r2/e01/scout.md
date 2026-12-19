I don’t know a pre-paper result that decides Question 1.1, and I have no certified spatial counterexample. The strongest lead I can give from memory is a **Paley quadratic-residue construction**: at \(p=47\) it gives two all-even planar projections and an exhaustive spatial search of only **117,649 candidates**. That is a search-space count, not a count of candidates passing the plane test.

**1. Prescribed projections: a concrete \(p=47\) instance.** For a prime \(p\equiv15\pmod{16}\), take the vertices of a regular \(p\)-gon indexed by \(I=\{0\}\cup Q\), where \(Q\) is the set of nonzero quadratic residues modulo \(p\). The historical ingredient is the classical quadratic-residue difference-set construction; the following *sum* count is what makes it useful here.

Let \(c_s\) count unordered pairs of distinct indices in \(I\) with sum \(s\). Then \(c_0=0\), since \(-1\) is a nonsquare. For \(s\ne0\), writing \(\chi\) for the quadratic character, the ordered representation count is \((p+3+2\chi(s))/4\), by the character identity \(\sum_x\chi(x)\chi(s-x)=1\). Since \(2\) is a square, the diagonal contributes \((1+\chi(s))/2\). Subtracting it and halving gives **\(c_s=(p+1)/8\)** for every \(s\ne0\). Chords are parallel exactly when their index sums agree, and no three vertices are collinear. Thus at \(p=47\) every planar projection count is **24 or 18**.

Take \(A=B\) equal to this 24-point set and use a height axis perpendicular to the chord joining indices \(0\) and \(1\). There are six double height fibres and twelve singleton fibres. Each singleton forces one triple. In each double fibre the selected triples form a \(2\times2\) zero-one matrix with no empty row or column: two matchings, four three-edge choices, or the full square. Hence there are exactly \(7^6=117{,}649\) supports realizing both projections, **without assuming injectivity**. One immediate pruning rule: any support invariant under swapping \(x,y\) fails at \(u=(1,-1,0)\), because a forced singleton supplies dot product zero and all nonzero values occur in opposite pairs.

**2. Projective \(F_4\): prune by even secants, not all secants.** The 24 projective points are also known as **Peres’s 24 rays** (*Two simple proofs of the Kochen–Specker theorem*, 1991); Coxeter’s *Regular Polytopes* is a classical source for the 24-cell symmetries. The useful incidence test here follows directly from the definition. For an infinity point \(q\), let \(k_L\) be the number of **retained** points on secant \(L\). For a generic normal perpendicular to direction \(q\),
\[
m_S=|S|-\sum_{L\ni q}(k_L-1).
\]
Thus, for even \(|S|\), the number of **even-cardinality secants** through \(q\) must be even. In particular, when listing possible infinity points on a chosen ordinary secant, keep only intersections with *another even-cardinality secant*. A three-point secant cannot supply the needed parity change. Recompute cardinalities after each deletion. This strengthens the chart filter; I have no verified surviving-chart totals.

**3. Polygon lifts: two exact filters.** For the proposed order-three masks, put \(F(X)=\sum_{i\in I}X^i\). The entire chord-parity test is the single congruence
\[
F(X)^2\equiv F(X^2)\pmod{4,\;X^p-1},
\]
because the coefficient of their difference at \(s\) is \(2c_s\). Modulo **two** the test would be vacuous. For surviving masks, a finite-field rank computation can give a conclusive *rigidity* certificate: clear denominators in the cyclotomic chord-ratio equations, then reduce at a prime \(q\equiv1\pmod p\) using an element of exact order \(p\). A nonzero \((|I|-3)\)-minor proves nullity exactly three in characteristic zero, since affine heights already give three kernel dimensions. A modular rank drop, by contrast, does **not** certify flexibility. A further explicit order-three test case is the same Paley family at \(p=79,\ g=23\): \(g\) has order three, preserves \(I\), and the planar counts are exactly **40 and 30**.

None of these planar counts certifies a lift. For Question 1.1 the missing evidence is still an explicit spatial support passing the two-secant cross-product counts as well as the generic and single-secant counts.
