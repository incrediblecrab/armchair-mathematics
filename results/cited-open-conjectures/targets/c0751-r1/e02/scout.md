I don’t know a certified three-dimensional counterexample. The strongest lead I can give from classical work is a **Paley difference set**: it supplies an explicit mask at \(n=127\) that passes the entire planar parity test, not just the doubling-symmetry filter. The remaining question for that mask is whether it admits a nonaffine lift.

1. **Regular polygons: Paley and Singer difference sets.** In \(\mathbb Z/127\), take \(I=\{0\}\cup\{x^2:x\ne0\}\). It has 64 elements and is doubling-invariant because \(2\) is a square modulo \(127\). The classical Paley difference-set parameters give \(|I\cap(s+I)|=32\) for every \(s\ne0\). Also, \(-1\) is a nonsquare, so \(-I\) is the complement of \(I\) with \(0\) added back. Thus
   \[
   |I\cap(s-I)|=32+\mathbf1_I(s),\qquad \mathbf1_I(s/2)=\mathbf1_I(s)\quad(s\ne0).
   \]
   Removing the diagonal and dividing by two gives **exactly 16 unordered chords of each nonzero endpoint sum**, and none of sum zero. Parallel chords of a regular odd polygon have the same endpoint sum, and no three vertices are collinear. Hence the planar projection count is \(64-16=48\) at every occupied chord normal and \(64\) elsewhere. This is not a spatial counterexample: before lifting, the normal to the polygon’s plane gives count \(1\). I would test this particular \(R(I)\) first. Full rank \(|I|-3=61\) after reduction at a prime \(p\equiv1\pmod{127}\), using a primitive 127th root in \(\mathbb F_p\), would certify rigidity in characteristic zero; a rank drop would not certify flexibility. For further masks, **Singer’s construction (1938)** gives doubling-invariant trace-zero sets in cyclic groups of orders \(63,85,127\), from \(PG(5,2),PG(3,4),PG(6,2)\), respectively. Their complements have even size. Unlike the Paley example above, Singer’s difference counts alone do **not** certify the endpoint-*sum* test.

2. **Integer spheres: use reflections to count chords exactly.** The shells have the classical signed-permutation symmetry of the cube, but there is a useful identity even for directions that are *not* shell symmetries. Let \(r_d\) be reflection in \(d^\perp\). For any selected subset \(S\) of an origin-centered sphere, the number of unordered chords parallel to \(d\) is
   \[
   \frac{|S\cap r_d(S)|-|S\cap d^\perp|}{2}.
   \]
   Indeed, the other endpoint of such a chord from \(p\) must be \(r_d(p)\); the subtraction removes fixed points. This gives an independent exact check on the Boolean equations. Once all chord counts and \(|S|\) are even, **only normals to planes through selected triples need checking**. At any other normal every level has size one or two, so the projection count is \(|S|\) minus the number of colliding pairs. That number is even by summing the chord counts over directions perpendicular to the normal.

3. **Tilted tetrahedral lattices: use Möbius inversion on projective flats.** The classical tool is the lattice-of-flats Möbius function (Whitney; Rota, 1964). Here it gives a chart-independent pruning rule. Give each spanned secant \(L\) weight \(a_L=|S\cap L|-1\), and each plane \(P\) spanned by a noncollinear triple weight
   \[
   b_P=1-|S\cap P|+\sum_{L\subset P}a_L.
   \]
   For a chart plane \(H\) avoiding \(S\) and a line \(D\subset H\), the exact number of occupied planes in the pencil through \(D\) is
   \[
   |S|-\sum_{L:\,L\cap H\in D}a_L+\sum_{P:\,P\cap H=D}b_P.
   \]
   Each occupied level contributes exactly one: the secant subtraction suffices for a collinear level, and \(b_P\) supplies the correction for a noncollinear one. Consequently, after the secant test passes and \(|S|\) is even, **every odd-weight plane \(P\) must have another odd-weight plane \(Q\) with \(P\cap Q\subset H\)**. The weights and intersection lines can be computed once per deletion list, before choosing \(h\). This tests the exceptional pencils exactly and can rule out chart families without relying on the coefficient cutoff \(|h_i|\le6\).
