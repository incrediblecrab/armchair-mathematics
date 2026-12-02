**I don’t know a pre-paper counterexample.** The three searches have useful exact controls from classical geometry, matroid theory, and topology. None of those controls settles the conjecture, but each can detect an error before a candidate polynomial is treated as evidence.

1. **Veronese sections: use a rational normal quartic and a parallel connection as controls.** Hirschfeld’s *Projective Geometries over Finite Fields* is a classical source for the underlying conic geometry. Under the quadratic Veronese map, a smooth conic becomes a rational normal quartic in its span, so a section with \(h\ge5\) retained points is \(U_{5,h}\). For two distinct rational lines meeting at \(p\), start with two copies of \(U_{3,q+1}\), take their matroid parallel connection at \(p\), then delete all unretained points, **including \(p\) if necessary**. This works because the two Veronese planes meet exactly at the image of \(p\), and any three points on either image conic span its plane. Thus the two occupancies and the crossing-retained bit really do determine the restriction. A double line or a conjugate pair cannot give a rank-five section.

2. **Pappus/non-Pappus: use circuit-hyperplane relaxation as an exact difference test.** Oxley’s *Matroid Theory* covers relaxation, parallel connection, and series/parallel duality. In the Pappus matroid, \(XYZ\) is a circuit-hyperplane; relaxing it gives the specified non-Pappus matroid. Consequently, for *every* occupancy vector \(z\), the two expanded-dual rank oracles must satisfy
   \[
   r_{\mathrm{nonP}}^*(z)-r_{\mathrm P}^*(z)
   =\mathbf 1\!\left\{\operatorname{supp}(m-z)=\{X,Y,Z\}\right\}.
   \]
   The reason is that relaxation changes the original rank on exactly one subset. This checks both the sign and the location of every rank change before flat enumeration. For inversion on a fixed interval of types \(a\le b\), the multiplicity of an intermediate flat type \(y\) is \(\prod_i\binom{b_i-a_i}{y_i-a_i}\); the simpler bottom-interval formula applies when \(a=0\).

3. **Projective-plane triangulations: test one triangulation before taking the union.** Kalai’s 1983 *Enumeration of \(\mathbb Q\)-acyclic simplicial complexes* is relevant background on simplicial spanning trees and torsion. Here the exact control is especially sharp: **one ten-face triangulation gives \(U_{9,10}\) over \(\mathbb F_2\) and \(U_{10,10}\) over \(\mathbb F_3\)**. Over \(\mathbb F_2\) its unique nonzero 2-cycle uses every face; over \(\mathbb F_3\), \(H_2(\mathbb{RP}^2;\mathbb F_3)=0\). For the union search, the five edge rows incident to \(\infty\) can be dropped over either field without changing *any* subset rank: those edges form a spanning tree, and projection to the non-tree edges is injective on the graph cycle space.

**Independent polynomial check.** Classical incidence inversion gives a shortcut directly from the supplied definitions, without an interval Möbius table. Put \(A_{st}=(-x)^{\rho_{st}}\) and \(B_{st}=(-1)^{\rho_{st}}\). The twisted reversed kernel is \(A^{-1}B\), so
\[
H^*=W^{-1}A,\qquad
W=\frac{B-xA}{1-x},\qquad
W_{st}=(-1)^{\rho_{st}}(1+x+\cdots+x^{\rho_{st}}).
\]
Only the bottom row of \(W^{-1}\) is needed: start with \(c_{\hat0}=1\), compute \(c_t=-\sum_{s<t}c_sW_{st}\), then return \(\sum_s c_s(-x)^{\rho_{s\hat1}}\). This gives an integer-polynomial cross-check on any proposed \(G\). For a candidate counterexample, one can then apply Sturm’s theorem **directly to the square-free part of \(H^*\)**, accounting for a zero at the origin separately. That certifies failure from the paper’s polynomial itself, independently of the conversion to \(G\).
