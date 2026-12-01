**I know of no counterexample from the pre-May-2026 literature.** The evidence quoted is consistent with the conjecture. In particular, H2 rules out a *universal separator at* \(-1/4\), not real-rootedness: a simple real root can cross that cut without colliding with another root. The following are the literature leads I would use for each test.

### H1 — Nested matroids and a direct flag formula

This is a **nested matroid** (also called a freedom matroid), and a special case of the laminar matroids of Fife and Oxley (2017). Writing \(T_s\) for truncation to rank \(s\), the exact construction is
\[
T_r\!\left(T_3(U_{2,\ell}\oplus U_{m,m})\oplus U_{n,n}\right).
\]
In the language of single-element extensions (Crapo, 1965), lengthening \(L\) places a point freely on the line; enlarging \(P-L\) places it freely in the plane. These are distinct operations even though neither changes the rank.

There is a short symbolic alternative to interpolation. The plane has just three nontrivial flag counts: **points** \(p=\ell+m\), **lines** \(h=1+\ell m+\binom m2\), and **point–line incidences** \(i=\ell+2\ell m+2\binom m2\). For a proper flag of prescribed ranks \(d_1<\cdots<d_k<r\), sum over weakly increasing plane ranks \(q_j\in\{0,1,2,3\}\). Set \(s_j=d_j-q_j\). The summand is
\[
w(q)\binom n{s_k}\binom{s_k}{s_{k-1}}\cdots\binom{s_2}{s_1},
\]
omitting profiles unless \(0\le s_1\le\cdots\le s_k\le n\). Here \(w(q)=1,p,h,i\) according as the profile visits neither rank \(1,2\), only \(1\), only \(2\), or both. This works because equal-rank nested plane flats must coincide, and the outside subsets form a Boolean chain. Thus **every flag count is linear in \(1,p,h,i\)** for fixed \(n\). This gives both the proposed separate degree bounds and an independent way to audit the shifted-binomial coefficients of \(Q\); it does not presume their signs.

### H2 — Projective binary codes and isomorph-free generation

A spanning restriction here is equivalently a **projective binary linear code of dimension five**: row operations change the basis, and column permutations forget the point order. McKay’s *Isomorph-free exhaustive generation* (1998) supplies the canonical-augmentation method; McKay and Piperno’s *Practical graph isomorphism, II* (2014) is the relevant canonical-labeling reference. Keeping points and hyperplanes in distinct color classes matters: it excludes projective dualities. Over \(\mathbb F_2\), the remaining ambient collineation group is exactly \(\mathrm{GL}(5,2)\).

An independent audit is available **before the spanning filter**. In addition to summing orbit sizes to \(\binom{31}{n}\), check the *number* of orbits against the coefficient of \(z^n\) in the Burnside inventory
\[
\frac1{9{,}999{,}360}\sum_{g\in\mathrm{GL}(5,2)}
\prod_{C\text{ cycle of }g\text{ on the 31 points}}(1+z^{|C|}).
\]
The two audits measure different things: orbit count versus labeled population. Mayhew and Royle’s *The matroids on nine elements* (2008) provides a small-size comparison; I do not know from memory of a published census giving the requested discriminants for all rank-five binary restrictions.

### H3 — Circuit-hyperplane relaxation and common interlacing

Oxley’s *Matroid Theory* (2nd ed., 2011) is a reference for spikes and circuit-hyperplane relaxation. For the stated matrix, the transversal determinant is \(\det(I+u\mathbf1_J^\top)=1+|J|\) in \(\mathbb F_2\). Distinct odd transversals differ on at least two legs; relaxing one leaves the others circuit-hyperplanes. Thus every prefix defines a matroid, **without requiring the relaxed matroid to remain binary**. Relaxing them all gives the tipless free spike.

For the initial flag computation, count **downward from a fixed upper flat**. A partial transversal on \(j\) legs contains \(\binom ji\) partial transversals on \(i\) legs. A union of \(j\) whole legs contains \(2^i\binom ji\) such transversals and \(\binom ji\) unions of \(i\) whole legs. An odd full transversal contains \(\binom ri\) partial transversals and no whole leg. At the allowed proper-flat ranks, these counts suffice to build every flag by multiplication and summation, without enumerating subsets of the ground set.

For the polynomial pencil, Foata–Schützenberger (1970) is the classical source for the Eulerian \(\gamma\)-expansion; Chudnovsky–Seymour (2007) give the relevant compatibility/common-interleaver criterion. **Test \(G_0\) and \(G_{2^{r-1}}\), not just \(G_0\) and \(\gamma(A_r)\):** the former need certify only the finite segment actually realized by relaxations. Common rational cuts with strict alternating signs at both endpoints certify the intervening polynomials by linearity. Failure to find such cuts is not a witness; an exact Sturm count on the square-free part at a specific integer \(k\) can distinguish a nonreal pair from a repeated real root.
