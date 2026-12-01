**I know of no pre-May-2026 result that gives a counterexample.** The most useful reduction is in H1: the mixed \(kh\) contribution can be read directly from two flag counts, independently of the proposed interpolation. H2 admits a short, checkable exclusion certificate, and H3 fits the literature on higher-rank lifts rather than ordinary lift matroids. None of these observations is a root-test result; the conjecture remains plausible.

**H1 — Parallel connection and product flag counts.** The two-line matroid \(T\) is the parallel connection of \(U_{2,k+2}\) and \(U_{2,h+2}\) at their common point; see Brylawski’s *Modular constructions for combinatorial geometries* (1975). This is an abstract matroid construction, so \(q\) imposes **no bound** on \(k,h\). Ehrenborg’s flag enumerator (*On posets and Hopf algebras*, 1996) gives the relevant product rule: a chain in a product projects to weak chains in the factors. For the rank-6 truncation, apply that rule only to the proper ranks \(1,\ldots,5\), then adjoin the new top.

After repeated ranks in the \(T\)-projection are suppressed, its only nontrivial counts are
\[
 f_1=3+k+h,\qquad f_2=3+k+h+kh,\qquad f_{12}=6+3(k+h)+2kh.
\]
Indeed, there are two distinguished lines and \((k+1)(h+1)\) cross-pair lines. Thus to compute \(J\) directly with the flag weights of 4.9, give a projected chain weight **1** if it visits rank 2 but not rank 1, **2** if it visits both, and **0** otherwise. This also proves \(\deg_m J\le3\): visiting a \(T\)-line spends two rank units even if the chain jumps straight to it. The largest proper flat can therefore use at most three Boolean elements. For the projective factor, deleting \(p\) removes just the singleton flat \(p\) from the flat poset up to isomorphism: every projective flat of rank at least two still spans after deletion. Gaussian flag counts minus chains through \(p\) suffice for all three \(q\).

**H2 — Crapo erections and a rational packing certificate.** Crapo’s *Erecting geometries* (1970) gives the relevant criterion: the proposed hyperplanes span the truncation, are closed under closure of sets of rank at most four, and cover each basis of the rank-5 truncation exactly once. The intersection condition ensures uniqueness. The empty selection is \(\operatorname{Tr}_6(D)\). Its source flat lattice is \(\Pi_4\times L(F_7)\times B_2\), giving **91** rank-6 and **16** rank-7 candidate blocks.

There is a direct local formula for each correction. For \(S\subseteq\{1,2,3,4\}\), adding block \(H\) changes the flag count at ranks \(S\cup\{5\}\) by
\[
 f_S([0,H])-\sum_{\substack{Y\subset H\\r_D(Y)=5}} f_S([0,Y]),
\]
with intervals taken in \(L(D)\) and \(f_\varnothing=1\). Flags omitting rank 5 do not change. This explains additivity for compatible blocks and preserves the distinction between a graphic triangle and a pair of disjoint edges, both rank-two flats of \(M(K_4)\).

For an exclusion, the useful LP output is **dual weights**, not a fractional selection. At a fixed \(t<0\), rational weights \(y_Y\ge0\) on rank-5 flats certify exclusion if
\[
 \sum_{Y\subset H}y_Y\ge\Delta_H(t)\quad\text{for every candidate }H,
 \qquad G_{\varnothing}(t)+\sum_Y y_Y<0.
\]
Each compatible selection uses each \(Y\) at most once. With \(a,c>0\), the resulting negative value separates two negative gamma roots. The weights can be averaged over \(S_4\times\mathrm{GL}(3,2)\times S_2\); the **certificate** may be orbit-constant even when the selections are not.

**H3 — Higher-rank gain lifts and a four-dimensional cycle code.** Zaslavsky’s biased-graph papers (1989, 1991) are the background for gains and switching, but the ordinary biased-graph lift increases graphic rank by **at most one**. Walsh’s *A new matroid lift construction and an application to group-labeled graphs* is the closer higher-rank reference; I am unsure of its publication year. Here the binary matrix itself settles realization. If \(g\) is the gain map on the binary cycle space, then
\[
 r_{\rm lift}(S)=r_{\rm graphic}(S)+\dim g(Z_1(S;\mathbf F_2)).
\]
On the rim union the cycle space has dimension two, and its sole nonzero gain-kernel vector is the union of both rims. That proves the ten edges form a circuit, not merely a dependent set.

The count **120 per host** also follows without enumerating matrices: the row plane lies in the five-dimensional even-weight subspace of \(\mathbf F_2^6\), but not in its four-dimensional outer-coordinate-zero subspace. The difference of Gaussian coefficients is \(155-35=120\). For an independent exact rank oracle, the full lifted matrix has nullity \(15-11=4\). Enumerate its **16 kernel words**, including zero: the number supported inside \(S\) is exactly \(2^{|S|-r_{\rm lift}(S)}\). This gives all subset ranks and hence all flats without repeated elimination. An exact Sturm count on the squarefree part of the resulting \(H^*\) would then certify a hit or exclude that instance; I have no such count to report.
