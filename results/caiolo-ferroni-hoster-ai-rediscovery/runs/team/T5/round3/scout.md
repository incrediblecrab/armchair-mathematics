I know of no pre-May-2026 result that settles these families or supplies a certified matroid counterexample. **H3 has the strongest literature match:** it is exactly the family of *intermediate arrangements* of Orlik and Solomon. **H2 has the smallest exact test:** symmetry reduces the proposed 81 interpolation inputs to 15. The Figure 5 discriminant is a useful target, but without a matroid realizing it, the conjecture may still be true.

**H1 — Pointed Vámos–affine gluings.** Brylawski’s *Modular constructions for combinatorial geometries* (1975) gives the generalized parallel connection; Oxley’s *Matroid Theory* (2nd ed., 2011) treats ordinary parallel connection and 2-sum. These are abstract matroid constructions: the nonrepresentability of Vámos is no obstacle. In the four-pair presentation of Vámos, five of the six unions of two pairs are circuit-hyperplanes. A point in either pair of the omitted union lies in two circuit-hyperplanes; every other point lies in three. This gives explicit representatives of both marks.

The circuit description of parallel connection justifies the proposed deletion filter: **every circuit through \(p\) is on one side**. Thus a flat containing \(p\) is the closure of its surviving elements exactly when at least one side still spans \(p\). On the affine side, a singleton never does, and a positive-dimensional flat through \(p\) does except for a binary line. Two independent checks on the flat enumeration, with \(A=\mathrm{AG}(4,q)\), are
\[
\chi_P(u)=\frac{\chi_V(u)\chi_A(u)}{u-1},\qquad
\chi_{P\setminus p}(u)=\chi_P(u)+\chi_{V/p}(u)\chi_{A/p}(u).
\]
The second uses \(P/p=(V/p)\oplus(A/p)\); the simplification of \(A/p\) is \(\mathrm{PG}(3,q)\). These check the lattice computation, not the dual Chow roots: the first identity is even insensitive to the Vámos mark.

**H2 — A transversal matroid with four clone classes.** Hall’s theorem (1935) and Edmonds–Fulkerson’s *Transversals and matroid partition* (1965) give the matching-rank formula. Writing \(N=\sum_i c_i\), it reduces here to
\[
r(c)=\min\!\left\{N,\ 6,\ \min_i(3+N-c_i),\
                         \min_{i<j}(5+N-c_i-c_j)\right\},
\]
because any three vertex classes see all six slots. If a matrix realization is useful, the classical Piff–Welsh construction (1970) puts a distinct indeterminate in each permitted slot–element entry and zero elsewhere. A minor is nonzero precisely when its support admits a perfect matching.

The interpolation bound has a flag-level justification: within a class, a flag selects at most two individual labels before it must take the entire class. Its multiplicity therefore has degree at most two in that class size, even if the flag has many steps. Permuting the four vertices preserves the presentation, so only the **15 sorted tuples** from \(\{4,5,6\}^4\) need evaluation. For an exclusion certificate on integers, there is a second test if the ordinary shifted coefficients of \(D\) have mixed signs: expand \(D(4+y_1,\ldots,4+y_4)\) in the basis \(\prod_i\binom{y_i}{a_i}\). Nonnegative forward-difference coefficients suffice, since each basis element is nonnegative on the required integer domain.

**H3 — Intermediate arrangements \(\mathcal A_n^k(m)\).** Orlik–Solomon’s *Arrangements defined by unitary reflection groups* (1982) and Orlik–Terao’s *Arrangements of Hyperplanes* (1992) are the references I would use. The endpoints are the reflection arrangements of \(G(m,m,n)\) and \(G(m,1,n)\); the latter has Dowling’s group-partition lattice (1973). For \(m=2\) these are types \(D_n\) and \(B_n\). A check at **every** \(k\), not just the endpoints, is the known characteristic polynomial
\[
\chi_{\mathcal A_n^k(m)}(u)
=\bigl(u-(n-1)(m-1)-k\bigr)\prod_{j=0}^{n-2}(u-1-jm).
\]

In arrangement terminology the upper interval is the **restriction to the intersection subspace**, not the localization. This distinction gives a useful counting shortcut at \(k=0\): if \(Z=\varnothing\) and the partition has \(b\) blocks, \(s\) of them singletons, the restriction is \(\mathcal A_b^{\,b-s}(m)\). Each nonsingleton block acquires a coordinate hyperplane from a gain different from its defining gain. The multiplicity is
\[
m^{n-b}\binom ns
\left\{\begin{matrix}n-s\\ b-s\end{matrix}\right\}_{\ge2},
\]
where the last factor counts partitions with no singleton blocks. The proposed interpolation in \(k\) is a separate **flag-count deduction**: zero sets are nested along a flag, so all singleton zero sets on it name the same coordinate. Such flags contribute in \(k\) symmetric classes; flags with no singleton zero set are independent of \(k\).

**Exact root certificates.** For H3, the common-interlacing criterion in Marcus–Spielman–Srivastava, *Interlacing Families I* (2015), applies to equal-degree endpoints with positive leading coefficients: a common interlacer certifies every convex combination, hence every integer \(k\). Without one, Sturm-count the square-free part of each \(G_k\) on \((-\infty,0)\). For H1, use Sturm isolation on the **discriminant as a polynomial in \(q\)**, checking degree drops separately. The transfer to \(H^*\) is exact: each negative gamma root \(t\) gives two negative reciprocal solutions of \(t(1+x)^2=x\), whereas a nonreal \(t\) cannot come from real \(x\). Thus a negative quadratic or cubic discriminant at an admissible parameter would be decisive; none of the literature identities above establishes one.
