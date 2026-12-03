I know of no pre-paper counterexample. **The two-hub tree at \((\Delta,t,h)=(8,4,2)\) can be ruled out exactly:** its distance spectral radius is strictly *larger* than the complete tree’s. For the other searches, the most useful classical tools are the Wiener edge-cut formula and the fact that a tree distance matrix has only one positive eigenvalue.

1. **Sibling redistribution (\(n=70\)).** The closest precedent I know is Fischermann, Hoffmann, Rautenbach, Székely and Volkmann, *Wiener index versus maximum degree in trees* (2002). For an edge cutting off \(s\) vertices, its contribution to the Wiener index \(W=\sum_{u<v}d(u,v)\) is \(s(n-s)\). The two proposed trees have the same multiset of cut sizes away from the three root edges: each has three expanded and three unexpanded subtrees rooted at depth two. At the root, the sizes change from \((31,23,15)\) to \((23,23,23)\). Thus spreading the pairs **increases \(W\) by exactly \(128\)**. This favors consecutive filling for mean distance, but does not order the spectral radii: \(2W/n\) is only the Rayleigh quotient at the all-ones vector.

2. **Two hubs (\(n=66\)).** For the rival \(H\), the central edge cuts off 33 vertices, eight edges cut off 8 each, and 56 leaf edges cut off 1 each. Hence
   \[
   \rho(H)\ \ge\ \frac{2W(H)}{66}
   =\frac{33^2+8(8)(58)+56(65)}{33}
   =\frac{8441}{33}>242.
   \]
   For the complete tree \(C_{66}\), remove its unique depth-three leaf \(z\). The remaining \(C_{65}\) has distance row sums \(120,169,232\) at depths \(0,1,2\). Give \(z\) weight 2 and every old vertex weight 1. Since \(d(u,z)\le5\), every old component ratio \((Dx)_u/x_u\) is at most \(232+2(5)=242\); the ratio at \(z\) is at most \(65(5)/2<242\). Collatz–Wielandt gives \(\rho(C_{66})\le242\), certifying the comparison without numerical eigenvalues.

3. **Expanded cores.** Classical AHU rooted-tree canonization, rooting at the center or subdividing a central edge, suffices to deduplicate the small unlabelled seeds. For the expanded trees, integer power iteration needs no stored distance matrix. For a current weight vector \(x\), compute its total \(B\) and each child-subtree total \(b_y\). Across a parent–child edge \(p y\),
   \[
   (Dx)_y=(Dx)_p+B-2b_y.
   \]
   One root distance sum therefore gives the entire product by a tree traversal. This makes the proposed exact ratio certificates practical even when expansion breaks most of the core’s symmetry.

**A shortcut for all three searches:** no Sturm sequence is needed once a rational separator \(q>0\) is proposed. For any zero-sum vector \(x\), the edge-cut identity gives \(x^\top D x=-2\sum_e(\sum_{v\in S_e}x_v)^2\le0\), where \(S_e\) is one side of edge \(e\). Thus \(D\) has only one positive eigenvalue. An orbit quotient \(Q\) inherits that eigenvalue because the Perron vector is constant on orbits, and every quotient eigenvalue lifts to \(D\). Consequently, **\(\det(qI-Q_{\rm rival})>0>\det(qI-Q_{\rm complete})\)** would be an exact counterexample certificate using just two determinant signs.
