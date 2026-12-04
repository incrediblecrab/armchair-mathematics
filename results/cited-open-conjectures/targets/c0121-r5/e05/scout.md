I don’t know a published counterexample or a theorem that settles the conjecture. The most useful prior constructions I know are **snake-graph perfect matchings** (Musiker–Schiffler, *Cluster expansion formulas and perfect matchings*) and **separation of additions** (Fomin–Zelevinsky, *Cluster Algebras IV: Coefficients*). They give exact coefficient calculations, not just Newton-polytope support. I’d apply them as follows.

1. **High powers in \(A_8\): count departures from the maximizing matching.** The snake-graph formula gives each diagonal’s expansion as a sum of matching weights, with polygon boundary edges specialized to \(1\). After dividing factor \(i\) by its leading term, write it as \(1+H_i\). At an offset \(u\) of deficit at most six, the normalized coefficient is exactly
   \[
   A_u(D)=\sum_{k_1+\cdots+k_5\le6}
      \left(\prod_i\binom{m_iD}{k_i}\right)
      [x^u]\prod_i H_i^{k_i},
   \]
   where \(m_i\) is the assigned base power. Every departure costs at least one unit of deficit. This gives the polynomial directly, without interpolation, and retains multiplicities when different choices yield the same exponent. Use the same normalization for the whole triple; the removed leading coefficient contributes the same positive factor to both sides of the log-concavity inequality.

2. **Flipped fan in \(A_8\): query the three coefficients directly in the flipped seed.** Separation of additions writes the coefficient-free expansion as \(x^g F_M(x^B)\), where the substitutions use the columns of \(B\) and \(F_M\) is the product of the factors’ \(F\)-polynomials with their prescribed powers. The skew adjacency matrix of the eight-vertex path has determinant \(1\), and mutation preserves that determinant. Thus a Laurent exponent \(\alpha\) asks for exactly one \(F_M\)-coefficient, at \(B^{-1}(\alpha-g)\). In particular the three layers are equally spaced in \(F\)-exponent space, with step \(B^{-1}e_y\), **not necessarily a coordinate step**. This gives an independent check on the fan-side exact division without assuming log-concavity survives a change of coordinates.

3. **Separator in \(A_{11}\): one Ptolemy flip isolates the seam dependence.** In either local octagon put \(v=p_{06}=(p_{05}+z)/p_{57}\). Then
   \[
   p_{46}=(p_{04}+v)/p_{05},\qquad
   p_{16}=(1+p_{15}v)/p_{05}.
   \]
   Here \(p_{04},p_{14},p_{15}\) are computed entirely in the subpolygon \(0,\ldots,5\). Consequently, fixing the \(p_{57}\)-exponent at \(-k\) selects exactly the \(v^k\) term: its entire seam dependence is \((p_{05}+z)^k\). The local coefficient at \(z^t\) is therefore \(\binom{k}{t}\) times a coefficient of a seam-free Laurent polynomial, with the requested \(p_{05}\)-exponent shifted by \(-(k-t)\). This works for every proposed power permutation and keeps precisely the dependence that matters when \(q\) varies at \(p_{05}\).

These are search reductions, not evidence of failure. For all three families the compatible factors already certify the good seed: the product there is a single monomial. What remains missing is an explicit bad slice in the other seed.
