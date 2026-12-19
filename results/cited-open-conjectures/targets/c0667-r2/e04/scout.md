I know of **no certified counterexample**. The most useful classical test case I know is the affine Dynkin tree \(\widetilde E_8\): it gives a nine-vertex connector with non-equivalent cospectral terminals, and both polynomials in the proposed resolvent test can be checked by hand. It is a test of the search, not a violation of the conjecture.

1. **Cospectral connectors.** Schwenk’s *Almost all trees are cospectral* (1973) is the classical source for the rooted-limb substitution technique. For an explicit seed, take \(K=\widetilde E_8\), a central vertex with arms of **1, 2, and 5 edges**. Put \(u\) one edge out on the length-2 arm and \(v\) two edges out on the length-5 arm. No automorphism exchanges them: their distances from the unique degree-3 vertex differ. Write \(\chi_F(x)=\det(xI-A_F)\). Deleting \(u\) leaves \(P_1\sqcup P_7\); deleting \(v\) leaves \(P_3\) and the tree with arms \(1,1,2\). The path recurrence gives exactly
   \[
   \chi_{K-u}(x)=\chi_{K-v}(x)=x^2(x^2-2)(x^4-4x^2+2).
   \]
   Deleting the **entire** \(u\!-\!v\) path leaves \(2P_1\sqcup P_3\), so the transmission numerator is \(x^3(x^2-2)\). One useful constraint on the hypothesis: at fixed terminal distance and fixed \(x>\rho(K)\), adding branches to the bare path *increases* the off-diagonal resolvent entry. Its walk expansion retains every old walk and adds positive terms. This does not order the gaps, because the diagonal entries and the energies at which splitting occurs also change.

2. **Mixed-floor edge centers.** Use depth-two trees as equality controls, not just stars. A root with \(p\) children, each with \(q\) private leaves, has Perron root \(\sqrt{p+q}\) by the three level equations. Thus \(p=2,q=3\) gives a **nine-vertex non-star exactly at \(\sqrt5\)** that must appear on the inclusive side of that threshold. For a half \(H\) with unit Perron vector \(z\) and root \(\rho\), the classical adjugate identity gives \(z_a^2=\chi_{H-a}(\rho)/\chi'_H(\rho)\), allowing the coordinate-product filter to be certified without floating-point eigenvectors. The same deletion data suffice for every surviving join: adding edge \(ab\) between halves \(H,J\) gives polynomial \(\chi_H\chi_J-\chi_{H-a}\chi_{J-b}\).

3. **Forked subdivision skeletons.** The classical tools here are the unsigned incidence-matrix identity and the Sachs determinant expansion. For \(M=BB^\top\), put \(w_v=\deg_S(v)+a_v\). On any induced subforest \(F\) of the skeleton, its principal-submatrix polynomial satisfies
   \[
   p_F(y)=(y-w_v)p_{F-v}(y)-p_{F-\{u,v\}}(y)
   \]
   for a leaf \(v\) with neighbor \(u\). **Keep \(w_v\) fixed under deletion**: these are principal submatrices, not new subdivision trees with recomputed degrees. This gives an integer polynomial of degree eight per allocation; multiplicity-aware Sturm counts at \(y=t^2\) then test the original adjacency threshold \(t>0\) exactly.

I have no exhaustive sector counts or strict same-order gap separation to report.
