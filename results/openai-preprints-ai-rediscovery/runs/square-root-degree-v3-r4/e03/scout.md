**The fully vertex-symmetric six-vertex graph search can be ruled out: every antipodal gate in that family has degree at least nine.** For the SOS pilot, the actual scalar optimum at \((n,d)=(9,3)\) is \(3/2\), and one explicit quartic constraint cuts off the proposed vector witness. Neither result settles \(P\). I do not know a published resolution of \(P\) or have a Lean proof of either answer.

**Graph properties: an orbit obstruction.** Split the vertices into triples \(A,B\). Fix the triangle on \(A\) present and the triangle on \(B\) absent, leaving the nine cross edges free. Write \(h(U)\) for the restricted gate when precisely the cross edges in \(U\) are present. Independent cyclic rotations of the triples give a \(C_3\times C_3\) action transitive on the nine edges. In the alternating sum
\[
\sum_{U\subseteq A\times B}(-1)^{|U|}h(U),
\]
every orbit except those of the empty and full sets contributes a multiple of three. The complement of the full-cross-edge graph is the triangle on \(B\), isomorphic to the triangle on \(A\). Thus \(h(A\times B)=-h(\varnothing)\), and the sum is \(2h(\varnothing)\ne0\pmod3\). This is a nonzero top Walsh coefficient on the restriction. No monotonicity or general graph evasiveness theorem is needed.

There is also a constraint for the **distinguished-vertex** search, where the preceding proof does not apply. Cycle the other five vertices. The edge orbits are the five spokes, a rim pentagon, and its diagonals. On graphs that are unions of these orbits, any antipodal invariant gate of degree below ten **must be the spoke bit or its negation**. Indeed, expand in the \(0/1\) edge basis, whose multilinear coefficients are integers by Möbius inversion. After identifying variables within each orbit, nonfixed monomial orbits vanish modulo five. A fixed monomial of degree below ten contains at most one whole edge orbit, so the resulting function is affine over \(\mathbb F_5\). An affine function on three bits taking only values \(\pm1\) depends on at most one bit: from its value \(c\) at zero, each nonzero increment must be \(-2c\), and two such increments give the forbidden value \(-3c\). Antipodality excludes a constant, and a relabeling exchanges the rim and diagonals. This fixes the values on eight graphs up to one sign; it does not exclude the distinguished-vertex family.

**Scalar cubics and the SOS pilot.** Let \(L\) and \(T\) be the sums of the singleton and triple coefficients of an antipodal cubic on nine signs, and let \(H_j\) be its unnormalized value sum on the shell with \(j\) negative signs. Elementary Krawtchouk counting gives
\[
f(\mathbf1)=L+T,\qquad H_1=7L+3T,\qquad H_2=20L.
\]
For the last identity, a singleton contributes \(28-8=20\), while a triple has each sign exactly 18 times. Hence \(L\le36/20\). But \(4L=H_1-3f(\mathbf1)\) is an even integer for a Boolean gate, so **\(L\le3/2\)**. Majority on three coordinates attains equality. This integrality argument is not itself a quartic SOS certificate.

A useful order-four constraint is the correlation triangle inequality. Write \(y_u=\sum_S a_S\chi_S(u)\) and set
\[
q=1+y_u y_v+y_u y_w+y_v y_w.
\]
Then \(q^2=4q\) modulo \(y_x^2=1\), using multipliers of degree at most two. Each \(y_x^2-1\) is a linear combination of the stated \(g_T\), so this gives a certificate of \(q\ge0\) at exactly the proposed order. Take \(u=\mathbf1\) and take \(v,w\) with disjoint pairs of negative coordinates. In the proposed vector Gram matrix, \(u\) has first component \(-1\); both other vectors have first component \(715/729\), and their centered sign vectors have inner product \(-16/9\). The Gram value of \(q\) is therefore
\[
(1-715/729)^2-\frac{16}{9}(19/243)^2=-\frac{620}{59049}.
\]
Thus **this particular quadratic witness has no degree-four pseudoexpectation extension**. That is a check on the pilot, not evidence that every quartic-feasible objective is at most three.

**Weighted recursion and literature baselines.** The Schramm–Steif revealment method gives a way to produce some of the requested negative certificates without optimization. For a decision tree computing a gate, let \(Q\) be its random queried set and \(p_i=\Pr(i\in Q)\). The variables \(X_i\mathbf1_{i\in Q}\) are pairwise orthogonal: condition just before the later query, whose sign is still fresh. Their inner products with \(f\) are \(\widehat f(\{i\})\), since an unqueried sign is fresh even given the terminal transcript. Bessel’s inequality gives \(\sum_{p_i>0}a_i^2/p_i\le1\). **If every reachable queried set lies inside a supported monomial**, assign each transcript to such a monomial. Inclusion probabilities can only increase, giving precisely the proposed certificate. Ordinary address gates satisfy this condition; an arbitrary decision tree need not.

Two established bounds delimit the gap. Bernstein’s univariate inequality applied to \(p(t)=\mathbb E_t f\), with independent signs of mean \(t\), gives \(|p'(0)|=|\mathrm{singletonSum}(f)|\le d\); odd majority has singleton sum asymptotic to \(\sqrt{2d/\pi}\). The Nisan–Szegedy junta theorem bounds the number of relevant variables by \(d2^{d-1}\) for \(d\ge1\), making each fixed-degree seed search finite. Neither bound supplies the missing uniform \(\sqrt d\) upper bound or a strict weighted seed.
