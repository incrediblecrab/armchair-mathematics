I know of no pre-May-2026 counterexample or theorem settling the conjecture. **H1 offers the strongest exclusion test:** at fixed \((r,n,h,k)\), the flag counts do not depend on *which* admissible circuit-hyperplanes are chosen. A passing range of \(k\) can therefore rule out more than the proposed lexicographic family.

**H1 — Constant-weight codes and stressed hyperplanes.** The modular-sum construction is the coloring of Graham and Sloane, *Lower Bounds for Constant Weight Codes* (1980). Two distinct \(r\)-sets of the same color cannot share \(r-1\) elements: their two differing elements would have to be congruent modulo \(n\). This works for composite \(n\) too. Filtering against \(B\) preserves the property. The matroid operation going the other way is **stressed-hyperplane relaxation**, studied by Ferroni, Nasr and Vecchi (2021 preprint): relaxing \(B\) makes all its \(r\)-subsets bases, while relaxing a selected circuit-hyperplane makes just that set a basis.

For \(T\subseteq\{1,\ldots,r-2\}\), let \(C_m(T)\) count subset chains of sizes \(T\) in an \(m\)-set, with \(C_m(\varnothing)=1\). The flag counts to invert are exactly
\[
 f_T=C_n(T),\qquad
 f_{T\cup\{r-1\}}=C_h(T)+kC_r(T)
 +\left[\binom n{r-1}-\binom h{r-1}-rk\right]C_{r-1}(T).
\]
Indeed, every flat below coatom rank is an ordinary subset, and every flag meeting coatom rank has a unique coatom. This gives a useful **exclusion versus realization** distinction: one can test every integer up to \(\lfloor(\binom n{r-1}-\binom h{r-1})/r\rfloor\) without constructing a packing. A pass excludes every placement with those block sizes; a hit still requires an attainable \(k\). In actual degree two or three, a negative discriminant is necessary and sufficient for a nonreal pair. Drop any vanishing leading coefficient before applying that test.

**H2 — Brylawski’s generalized parallel connection.** The untruncated geometry is the generalized parallel connection of the two projective geometries along \(PG(c-1,q)\); the common restriction is modular on both sides. The source is Brylawski, *Modular Constructions for Combinatorial Geometries* (1975). The multiplicity in the question has a direct check: choose \(I\le U,\ J\le A,\ K\le B\), then choose the two graph maps \(J\to U/I\) and \(K\to U/I\) independently. This gives the factor \(q^{(c-i)(j+k)}\) and explains why the interval below that flat has the same construction with dimensions \((i,j,k)\).

An independent check on the untruncated lattice is its characteristic polynomial. Writing \(P_s(z)=\prod_{\ell=0}^{s-1}(z-q^\ell)\), modular gluing gives
\[
 \chi(z)=P_{c+a}(z)P_{c+b}(z)/P_c(z).
\]
This checks the Möbius computation, **not** real-rootedness of the dual Chow polynomial. For the all-\(q\) test, use square-free decomposition over \(\mathbb Q(q)\) before discriminant isolation: a persistent repeated factor would make the raw discriminant identically zero. Isolate exceptional denominator, leading-coefficient and square-free discriminant zeros, sample the intervening intervals, and specialize exceptional prime powers separately. Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry* (2nd ed., 2006), is a reference for these exact methods.

**H3 — Vámos series classes and cyclic complements.** Oxley, *Matroid Theory* (2nd ed., 2011), is a source for the Vámos matroid and series/parallel duality. There are five unordered point-pair orbits: within a degree-three leg, within a degree-two leg, across the two degree-three legs, across the two degree-two legs, and across unlike legs. Here degree refers to the graph of the five forbidden pair unions. For unlike legs, retain both assignments of unequal multiplicities.

Two independent checks are available. First, a dual flat has a **cyclic complement** in the parallel expansion: its complement restriction has no coloop. Thus for \(J=\{i:m_i-v_i>0\}\), reject \(v\) exactly when some class with \(m_i-v_i=1\) is a coloop of \(V|J\); a class with two remaining copies cannot contribute a coloop. Second, the dual must have exactly **41 circuits** at every multiplicity. They complement the expansions of the five four-point hyperplanes and the \(\binom83-5\binom43=36\) ordinary three-point hyperplanes. When both multiplicities exceed one, a four-circuit survives exactly when an original four-point hyperplane contains both inflated points. This verifies the proposed \(AB\) versus \(CD\) contrast before computing any polynomial.

Wagner and Wei (2009) established the half-plane property for the Vámos **basis-generating** polynomial. That is a different polynomial: its stability does not certify anything about these dual Chow zeros. I have no expanded dual Chow polynomial with a failing exact root count; the conjecture remains open on this evidence.
