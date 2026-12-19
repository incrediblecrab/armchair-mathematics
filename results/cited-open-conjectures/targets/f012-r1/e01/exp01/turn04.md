REPORT:

The invariant-simplex pruning hypothesis works. It rules out a counterexample for the fixed-interior-lattice-point case, the cyclic triple cuts, and the thin-simplex products with simultaneous reversal. It does not settle Question 4.36 for other triangulations.

The reason is that for a join \(S*K\), every maximal simplex contains \(S\). Thus the zero-box summand in (15) is the same reduced Stanley–Reisner ring as that of the quotient fan over \(K\). When \(K\) projects to the triangulated boundary of \(Q\), this fan refines the normal fan of \(Q^\circ\). The pullback \(D\) of the invariant ample class of \(Q^\circ\) has \(D^N\ne0\) by the projection formula. Consequently \(1,D,\ldots,D^N\) give fixed lines in every degree \(0,\ldots,N\), **without requiring the triangulation to be regular**. For an orbit of height-\(h\) box points in the relative interior of the cone on \(S\), summing the copies of \(D^j\) over the orbit gives a fixed line in degree \(h+j\).

**Fixed interior point.** Cone the boundary restriction of the given triangulation from the fixed lattice point. Here \(N=\dim P\), so the zero box alone covers every possible degree. For the nonregular \(C_5\) control of Example 3.23, Definition 2.10 gave trivial multiplicities \((1,2,3,2,1)\); for its nonreflexive dilates by \(2\) and \(3\), they were \((1,11,42,27,3)\) and \((1,37,209,150,12)\).

**Cyclic triple cuts.** In the oriented strip coordinates, put \(u=\min_i\ell_i(x)\) and \(v=\max_i\ell_i(x)\). The join weights on \(a,b,K\) are respectively \(1-v,u,v-u\): when \(v>u\), the residual point has strip minimum \(0\) and maximum \(1\), hence is the unique lift of its quotient-boundary point. Restricting the alcove triangulation there gives the invariant join. Its \(N=n-2\) equals the degree: \(P\) has no interior lattice point, but \(2P\) contains the all-ones vector in its interior.

Exact fixed-point counts multiplied by the extended determinant gave these full-group trivial multiplicities, in ascending degree:

| \(n\) | Trivial multiplicities for \(D_n\times C_2\), of order \(4n\) |
|---:|---|
| 4 | \(1,1,1\) |
| 6 | \(1,1,4,1,1\) |
| 8 | \(1,3,13,15,13,3,1\) |
| 10 | \(1,4,47,154,272,154,47,4,1\) |

In particular, at \(n=10,m=3\), the identity coefficient is \(5074\) and the \(CR^2\) trace is \(-4\), but the full group sum is **\(6160\)**, not zero.

**Thin-simplex products.** Subtracting each column minimum from every row gives the quotient-boundary link, with the staircase triangulation restricted to it. For \(n\ge2,\ r\ge1,\ q\ge2\), the \(q-1\) nonzero diagonal box points all have height \(r\); reversal pairs \(a\) with \(q-a\), giving \(\lfloor q/2\rfloor\) orbits. Thus, with \(N=(n-1)(2r-1)\), the trivial multiplicity in degree \(m\) is at least
\[
\mathbf1_{[0,N]}(m)+\lfloor q/2\rfloor\,\mathbf1_{[r,r+N]}(m).
\]
These intervals cover every degree through \(N+r\), the degree of the product since each factor has codegree \(r\). All **80** exact character computations for \(2\le n\le5,\ 1\le r\le4,\ 2\le q\le6\) met this bound. For \((n,r,q)=(2,2,3)\), the multiplicities were \((1,4,16,23,12,2)\): even in degree \(5\), beyond the zero-box interval, the identity coefficient was \(4\) and the group sum was \(8\).
