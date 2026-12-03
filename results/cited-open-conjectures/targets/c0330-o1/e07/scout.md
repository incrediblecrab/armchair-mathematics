**No counterexample identified.** The third hypothesis admits a pencil-and-paper check: the proposed exchange inequality gives \(D\le114\) for \(p=9\) and \(D\le119\) for \(p=10\), both below \(121\). This excludes those two exchanges without assuming that any allowed chord is present. It does not settle the conjecture.

1. **Large exchanges — use a degree-sum bound before enumerating chord subsets.** Write \(a=e(M)\), \(b=e(M[T])\), and \(g=\sum_{x\in X}\min(p,11-\deg_M x)\) for one record. Because paired records have the same \(b\), replacing \(\min(g_X,g_Y)\) by their average bounds the paired contribution by the larger of the two individual scores \(2a-b+g\). For *every* chord subset \(M\), degree summation gives
   \[
   2a-b+g
   =p^2+\#\{\text{edges of }M\text{ meeting }T\}
       +\sum_{x\in X}\min(11-p,\deg_M x).
   \]
   If \(r\) of the seven path positions lie in \(X\), at least \(L(r)=\binom r2-\max(0,r-1)\) of the 15 **allowed** chords lie wholly in \(X\): at most \(\max(0,r-1)\) pairs there are consecutive. Thus at most \(15-L(r)\) selected edges meet \(T\), and only the \(r\) path positions contribute to the sum. With \(o=17-7=10\), the stated exchange bound becomes
   \[
   D\le(10-p)11+2+p^2+15+
       \max_{0\le r\le7}\bigl((11-p)r-L(r)\bigr).
   \]
   The last maximum is \(5\) for \(p=9\) and \(2\) for \(p=10\), giving the bounds above. This is a deduction from the supplied inequality, not a result I attribute to a paper.

2. **Row-mask census — use McKay’s canonical augmentation** (*Isomorph-free exhaustive generation*, 1998). The object to canonicalize is the **colored graph containing \(J\), \(H\), and the mask incidences together**. With \(J,H\) fixed, two assignments are equivalent only if an automorphism of \(H\) on rows and an automorphism of \(J\) on columns carry one incidence relation to the other, respecting any named cover vertices. A regression case is \(H=C_4\): give two rows mask \(\{c_1\}\) and the other two empty masks. Adjacent marked rows and opposite marked rows have identical mask histograms, even refined by row degree, but are inequivalent. A generator should retain both before applying repair constraints. This tests the quotient; it is not evidence that the reported census actually lost a case.

3. **Mixed defect — use a binary-matrix flow test.** Gale–Ryser is useful for unrestricted margins; Ford–Fulkerson flow is the appropriate classical tool once a proposed second repair forbids individual cells. Let \(W\) be the first ten copy vertices, \(uv\) the unique edge of \(F[B]\), and \(w\) the degree-seven outsider. The six incidence row sums are exactly
   \[
   r_i=8-\mathbf1_{i=w}-\mathbf1_{i\in\{u,v\}},
   \qquad \sum_i r_i=45.
   \]
   For fixed roles in the \(uv\)-repair, first reject conflicts with known edges inside \(B\) or \(W\): **the first marked edge \(e\) is still present in \(F-uv\)**. Give each permitted \(B\)-to-\(W\) cell capacity one and each column \(j\) capacity \(8-\deg_{F[W]}j\). A flow of 45 realizes all six row sums on one shared matrix. That is an exact paired-repair screen, not a saturation certificate.

For an end-to-end control, the classical path-saturation work of Kászonyi and Tuza (1986) suggests a concrete equality host: let \(T\) have a root with three children bearing \(4,2,2\) leaves. Then \(K_4\vee T\) is a 16-vertex, 65-edge positive control for the \(P_6\) case. Deleting any one edge gives a 64-edge **negative** control: adding that edge back still produces no forbidden copy. For a genuine 64-edge candidate, the decisive negative test is an exact path search in the common neighborhood of **every** original four-clique, not just maximal four-cliques; the positive certificate must give four centers and six ordered path vertices for every missing-edge addition.
