I don’t know a counterexample from the pre-May-2026 literature, or a published dual Chow polynomial computation for these particular families. The conjecture may be true. The cleanest comparison I see is **H2 with \(k=0\): compare \((p,q)=(3,3)\) with \((4,4)\) at rank eight.** Both diagonal dependencies split, but the rank of their union stays eight, so no truncation is needed to match ranks.

**H1 — finite-geometry codes and reduction modulo a prime.** Hamada’s work on incidence-matrix \(p\)-ranks (1968) and Delsarte, Goethals and MacWilliams on generalized Reed–Muller codes (1970) are directly relevant. Here the ternary line span is the quadratic evaluation code on \(\mathbb F_3^2\), and its orthogonal complement is the affine-linear evaluation code. Consequently, for the full line set \(L\) and any set \(U\) of unit-column locations,
\[
r_{\mathbb F_3}(L\cup U)=6+
\operatorname{rank}_{\mathbb F_3}\big[(1,x,y)^{\mathsf T}\big]_{(x,y)\in U}.
\]
This certifies both assertions needed for the construction: no individual unit lies in the line flat, and three noncollinear units restore rank nine.

Deleting a whole parallel class is **not** equivalent to deleting one line. One missing line is recovered over either field by subtracting the other two lines of its class from the all-ones vector. With a whole class missing, the ternary rank is still six: the squares of the three remaining direction forms span the homogeneous quadratics. The rational rank, however, falls to seven: the constant vector and the two-dimensional contrast spaces from each of three directions are mutually orthogonal. These give exact checks before flag enumeration. For arbitrary subsets, Fink and Moci’s *Matroids over a ring* (2016) gives a useful framework: the rational-to-ternary rank loss is exactly the number of nonzero Smith invariant factors divisible by three.

**H2 — punctured product codes and bidegree interpolation.** The full tensor grid generates a product of two dimension-three Reed–Solomon evaluation codes (Reed and Solomon, 1960; product-code background in MacWilliams and Sloane, 1977). Keeping selected pairs is puncturing: their rank is nine minus the dimension of the space of bidegree-at-most-\((2,2)\) polynomials vanishing on those pairs. This measures dependencies that neither row nor column restrictions can detect.

For the twelve pairs at \(k=0\), this gives an exact control for *every* proposed move. A vanishing polynomial has zero odd-in-\(s\) part because both signs of \(s\) occur at each of six distinct \(t\)'s. The unchanged groups at \(s^2=1,4\) then force its odd-in-\(t\) part to vanish too. What remains is a bilinear form in \((s^2,t^2)\), constrained at
\[
(1,1),\quad(4,4),\quad(9,p^2),\quad(9,q^2).
\]
If \(p=q\), these impose three independent conditions, giving rank eight. If \(p\ne q\), the form must vanish identically on \(s^2=9\); the first two points then force it to be zero, giving rank nine. Thus a one-endpoint move changes the ambient rank, whereas the symmetric two-endpoint move isolates the dependency change. This is a deduction from interpolation, not a published Chow calculation.

**H3 — laminar capacities and flag enumeration.** Fife and Oxley, *Laminar matroids* (2017), give the capacity-set framework for precisely this direct-sum/truncation construction. Count **weak** rank chains in the children, even when the requested parent chain is strict: one child can stay fixed while the other grows. Below a parent cap, sum the products of the two child counts over coordinatewise weak rank sequences that add to the requested ranks. At the cap there is one top flat; strip its occurrences rather than summing over child completions.

For a uniform leaf \(U_{k,N}\) with below-cap ranks \(0=d_0\le\cdots\le d_h<k\), its factor is
\[
\prod_{i=1}^{h}\binom{N-d_{i-1}}{d_i-d_{i-1}}.
\]
Its degree in \(N\) is \(d_h\le k-1\). This proves the proposed bidegree bound \((1+3,\,2+4)=(4,6)\) before interpolation, so the \(5\times7\) grid is sufficient, not merely a fit. For an independent small-instance flag check, Björner’s EL-labeling of geometric lattices (1980) computes flag \(h\)-numbers by maximal-chain descent sets; dual-order flag counts use reversed ranks.

**Exact root certificates.** Sturm and subresultant methods as presented by Basu, Pollack and Roy (2006) apply to all three tests. In the gamma expansion, a root \(u\) of \(G\) lifts via \(u(1+x)^2=x\); a nonreal \(u\) therefore cannot lift to a real \(x\). With nonnegative gamma coefficients and positive constant term, a negative-root Sturm count below the square-free degree is decisive. For H3, if a ray’s discriminant vanishes *identically*, first take the square-free part over \(\mathbb Q(s)\) and handle exceptional specializations separately. An identically zero discriminant signals a persistent repeated factor, not a counterexample.
