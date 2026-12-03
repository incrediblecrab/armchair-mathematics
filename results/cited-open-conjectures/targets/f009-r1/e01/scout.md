**A face-valid counterexample in any of the three families must have a negative multiplicity: nonpolynomiality can be ruled out.** I don’t know a pre-paper construction giving such a multiplicity. The most useful older result I know here is McMullen’s coefficient-period bound in *Lattice invariant valuations on rational polytopes* (1978).

Fix \(g\), put \(H=\langle g\rangle\), and let \(\pi_H\) average over \(H\). Then \(D=P_g=\pi_H(P)\). Each face \(F\) of \(D\) lifts to the \(H\)-stable face \(Q=P\cap\pi_H^{-1}(F)\): pull back an exposing functional for \(F\). If \(\dim Q>1\), the hypothesis supplies an \(H\)-fixed lattice point in \(Q\), hence in \(F\). If \(Q\) is an edge, it either projects isomorphically to an integral edge or collapses to its midpoint when \(g\) exchanges its endpoints. Thus **every positive-dimensional face of \(D\) contains a lattice point, and every nonintegral vertex is a half-integral midpoint**.

McMullen’s bound now says that all positive-degree coefficients of the Ehrhart quasipolynomial of \(D\) are constant; only the constant term can have period two. Its generating series therefore has at most a simple pole at \(-1\). If a nonintegral midpoint occurs, the exchanged edge direction is a \(-1\)-eigenvector of \(g\), so \(\det(I-tg)\) cancels that pole. The factor at \(1\) has order \(1+\dim D\), enough to cancel the pole there as well. This argument uses the face hypothesis, not effectivity.

**This gives exhaustive degree cutoffs.** Ehrhart–Macdonald reciprocity on each fixed polytope gives
\[
t^{d+1}\varphi[t^{-1}]
=(1-t)\det(I-\rho t)\sum_{m\ge1}\chi^*_{mP}t^m.
\]
Hence \(\deg\varphi\le d\) and \(\varphi_d=\chi^*_{P}\). Also \(\varphi_1\) is effective because affine functions embed, by evaluation, in the functions on \(P\cap M\). For full-dimensional binary \(P\), there are no interior lattice points, so the same identity gives \(\varphi_{d-1}=\chi^*_{2P}\). Consequently the only degrees needing multiplicity tests are **\(2,3,4\) for the binary \(V\) family and \(2,3\) for both four-dimensional families**.

1. **Binary \(V\): prune by projected vertices before enumerating faces.** If the average of a four-word \(V\)-orbit is a vertex of \(\pi_V(P)\), reject the candidate. Its lifted face contains four distinct cube vertices, so has dimension at least two. Yet it cannot contain a \(V\)-fixed word: such a word would equal the projected vertex, and an average of distinct binary words is not binary. For exact dilate counts, use inequalities or a fixed-dimensional lattice-point method such as Barvinok’s (1994), not just sums of words. The tetrahedron with vertices \(000,110,101,011\) illustrates the distinction: \(111\in 2P\) is not a sum of two vertices. For face-test controls, Stanley’s *Two poset polytopes* (1986) gives a useful family: in an order polytope with a coordinate action by poset automorphisms, the coordinatewise least vertex of each face is stabilizer-fixed.

2. **\(C_4\): one odd planar count suffices.** For a face-valid candidate let \(D=P_{g^2}\), in the lattice \((x,y,x,y)\cong\mathbb Z^2\). Write \(a=\operatorname{area}(D)\) in these lattice coordinates and \(b=\#(\partial(2D)\cap\mathbb Z^2)/4\). Pick’s theorem applied to \(2D\) determines the even constituent; McMullen’s bound then gives the exact formula
   \[
   L_D(m)=am^2+bm+1+\bigl(L_D(1)-a-b-1\bigr)\mathbf1_{m\ {\rm odd}}.
   \]
   Thus the polygon vertices, a boundary gcd sum, and \(L_D(1)\) determine the entire involution trace. The same shortcut applies to the transposition polygon in the \(S_3\) family.

3. **\(S_3\): use the square circuit to certify the proof obstruction, separately from the character test.** The relevant older reference is Gelʹfand–Kapranov–Zelevinsky, *Discriminants, Resultants, and Multidimensional Determinants* (1994). For an empty primitive parallelogram the face discriminant is \(c_{00}c_{11}-c_{10}c_{01}\). Equality of the two coefficients at each height makes it vanish identically on the invariant coefficient space. This exactly certifies the proposed local singularity, but gives no sign information about \(\varphi_i\). A face witness list and a negative character inner product in degree \(2\) or \(3\) remain decisive.
