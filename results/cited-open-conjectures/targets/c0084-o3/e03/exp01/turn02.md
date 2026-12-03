REPORT:

**No spherical affine \(C_2\) top \(U=w_0t_{(A,B)}\) is a counterexample.** In this family, \(q_U(x)=0\) alone forces zero defect throughout \([x,U]\); the neighbor test is unnecessary.

For all 91 tops with \(0\le B\le A\le12\), I computed the full Bruhat intervals by reduced subwords and counted reflection neighbors by single-letter deletions, including noncovers. Across 195,832 full-flag vertices, 37,072 had zero defect. **None had a positive-defect vertex above it**, as checked independently by propagation down Bruhat covers. The chord formula agreed at all 24,479 top–coset pairs.

There is also an all-parameter certificate. Write \(S=A+B\), \(D=A-B\), and \((p,r)\) for the absolute coordinates of a coset point in decreasing order. Spherical dominance is coordinatewise in \((p,p+r)\): the simple-coroot coefficients of \((A,B)-(p,r)\) are \(A-p\) and \(S-p-r\). Thus the polygon is given by \(p\le A,\ p+r\le S\). Each other lattice point on one of the four root-direction chords contributes exactly one reflection. The four reflections fixing the coset cancel the \(+4\) in \(\ell(U)=4A+2B+4\).

With \(h_+=\max(h,0)\), the unrounded chord excess simplifies to
\[
Q=2A-2(p-B)_+-2(r-B)_+-(p-r-D)_+-(p+r-D)_+.
\]
The two diagonal chords give the entire rounding correction:
\[
q_U=Q-\big((S-p-r)\bmod 2\big)
\big(\mathbf1_{p-r<D}+\mathbf1_{p+r<D}\big).
\]
In particular, dilation by \(n\) gives \(nQ\) minus at most two, with no loss for even \(n\).

For \(0<B<A\), the formula vanishes on \(p=A\) and \(p+r=S\). Every other lattice point lies in the convex hull of the signed permutations of \((A-1,B)\). The unrounded \(Q\) is concave and Weyl-invariant: its two diagonal penalties use the unordered pair \(\{|X-Y|,|X+Y|\}\). Hence \(Q\ge Q(A-1,B)=3\) there. The exact defect is even and loses at most two, so it is at least \(2\), attained at \((A-1,B)\). Its maximum is \(2A\), attained at \((S\bmod 2,0)\).

The degenerate rays give \(q_U=4\lfloor(A-p-r)/2\rfloor\) for \(B=0\), and \(q_U=2(A-p)\) for \(B=A\). Thus even the diamond’s extra zero layer, \(p+r=A-1\), cannot hide positivity above it: both \(p\) and \(p+r\) are nondecreasing in spherical dominance. This rules out the entire proposed family, not counterexamples for nonspherical tops.
