**No counterexample identified.** Wall’s unitary conjugacy-class parametrization rules out the entire proposed family: for every \(5\le n\le12\), the action of \(\mathrm{PSU}_n(2)\) on nondegenerate planes has \(\delta\ge 39/125>89/325\). I do not know the Held or \(E_7(2)\) class sums from memory, so those actions remain unresolved here.

**Unitary groups — an exact exclusion.** The source is G. E. Wall, *On the conjugacy classes in the unitary, symplectic and orthogonal groups* (1963). The following lower bound is a deduction from the parametrization, not a result I attribute to Wall.

Use only regular semisimple elements, and allow at most one eigenvalue orbit of each length \(d\) under \(a\mapsto a^{-2}\). These elements are all derangements: a nondegenerate invariant subspace selects a union of whole orbits, there is no orbit of length two, and we selected at most one of length one. Thus there is no need to count Jordan blocks to **exclude** these parameters.

Here is a reproducible exact bound, including the determinant correction. Put \(Q_d=2^d-(-1)^d\), \(s_d=(1-(-2)^d)/3\), and write \(\mu_k\) for the group of \(k\)-th roots of unity. For \(j\in\mu_3\), the number of eigenvalues of exact period \(d\) whose orbit has determinant \(j\) is
\[
 A_{d,j}=\sum_{e\mid d}\mu(d/e)\,
       |\{a\in\mu_{Q_e}:a^{s_d}=j\}|,
\]
where \(\mu\) in the sum is the Möbius function. The corresponding orbit weight in the full unitary group is \(A_{d,j}/(dQ_d)\): each orbit has \(d\) representatives and its torus factor has order \(Q_d\). Weights multiply for the distinct lengths selected here.

For \(d\ne3\), round \(3\min_j A_{d,j}/(dQ_d)\) **down** to \(b_d/100\). For \(d=3\), use the total weight over all determinants, \(2/9\), rounded down in the same way. This gives
\[
 (b_1,\ldots,b_{12})=(100,0,22,20,18,14,13,11,10,9,9,8).
\]
The exception at \(d=3\) is legitimate: in every selection of total dimension \(n\ge5\) using length three, another length is present. Fix the length-three determinant first; the other factors each supply at least \(b_d/300\) for **each** determinant value. Conditioning on determinant one multiplies the full-unitary mass by three. Passing from \(\mathrm{SU}\) to \(\mathrm{PSU}\) does not change the proportion, since scalars fix every plane. Consequently
\[
 \delta\ \ge\ [X^n]\prod_{d=1}^{12}(1+b_dX^d/100).
\]
The minimum coefficient for \(5\le n\le12\) is \(39/125\), at \(n=11\). For the priority case \(n=6\), there is an even shorter certificate: lengths \(5+1\) contribute \(2/11\), and length \(6\) alone contributes \(18/(6\cdot21)=1/7\). These disjoint classes already give \(25/77>89/325\).

**Held group — use the ordinary character table first.** The classical source is Conway, Curtis, Norton, Parker and Wilson’s *ATLAS of Finite Groups* (1985). For \(H=\mathrm{Sp}_4(4):2\), let \(\pi=1_H^{He}\). Each missed class represented by \(c\) contributes exactly \(1/|C_{He}(c)|\). Thus the first test needs only the *ambient* table: sum these reciprocals over all classes of order divisible by seven, not just classes of order seven. If that is inconclusive, a verified subgroup fusion gives
\[
 \pi(c)=|C_{He}(c)|
 \sum_{\substack{[h]_H\\h\sim_{He}c}}\frac1{|C_H(h)|}.
\]
Its zero set gives the exact answer; fixed points in the degree-2,058 representation provide an alternative that avoids fusion ambiguity. I do not recall the zero set reliably.

**\(E_7(2)\) — use centralizer orbits, not individual weights.** Carter’s *Conjugacy classes in the Weyl group* (1972) supplies the Weyl-class framework. A concrete model for the 56 weights is
\[
 \pm\left(e_i+e_j-\tfrac14\sum_{k=1}^8e_k\right),\qquad 1\le i<j\le8.
\]
Steinberg’s connected-centralizer theorem for semisimple elements in a simply connected algebraic group, together with Lang–Steinberg, explains the important correction in the hypothesis: a Frobenius-stable **centralizer orbit** of parabolics has a rational member. Its centralizer parabolic contains a Sylow \(2\)-subgroup, so every commuting unipotent part is covered by a rational conjugate. Counting only individually fixed weights can therefore give a false counterexample. The six order-129 classes specified in the question give \(6/129\) as a check, but I do not have the missed-torus counts needed to decide this action.
