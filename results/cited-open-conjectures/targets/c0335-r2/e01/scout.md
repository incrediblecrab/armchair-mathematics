**The 18-vertex two-hub tree is not a counterexample:** its distance spectral radius is strictly larger than the complete tree’s. I don’t know a pre-paper counterexample, and this one comparison does not settle the conjecture.

1. **Last-level packing.** The relevant literature term is *Volkmann tree*. Fischermann, Hoffmann, Rautenbach, Székely and Volkmann, “Wiener index versus maximum degree in trees” (2002), established the minimum-Wiener-index result for trees of fixed order and maximum degree. It gives a one-sided spectral test: if the edge cuts of a candidate \(T\) have side sizes \(s_e,n-s_e\), then the all-ones Rayleigh quotient gives
   \[
   \rho(T)\ \ge\ \frac{2W(T)}n=\frac2n\sum_e s_e(n-s_e).
   \]
   Thus any triple whose mean distance exceeds a certified upper bound for the packed tree can be discarded. A larger Wiener index *alone* does not discard it.

2. **Two central hubs.** This is an edge-rooted construction whose height-one version is the classical double star. For \((\Delta,h,q,r)=(4,2,2,2)\), the central edge splits \(9:9\), four edges split \(4:14\), and twelve split \(1:17\). Hence \(\rho(T)\ge 2(81+224+204)/18=509/9\). For the complete comparator \(C\), let \(A\) be the root branch containing the extra leaf. Order the vertex types as: root; level-one vertices inside and outside \(A\); the extra leaf’s parent, its siblings, and the level-two vertices outside \(A\); then the extra leaf. Direct distance sums give
   \[
   x=D_C\mathbf1=(31,39,41,53,55,57,69),\qquad
   D_Cx=(1721,2117,2235,2811,2945,3059,3611)
   \]
   on representatives of those types. The Collatz–Wielandt upper bound therefore gives the exact separation **\(\rho(C)\le1721/31<56<509/9\le\rho(T)\)**.

3. **Grafted seeds.** The seeds are *unrooted, unlabelled binary tree shapes*. Starting from the claw, subdivide each possible edge and attach one new leaf there; deduplicate by the classical Aho–Hopcroft–Ullman tree-isomorphism method. This enumeration is exhaustive because deleting a leaf and suppressing its degree-two neighbour reverses the step. For the graft quotient, write \(d,e\) for source and target depths. Between distinct grafts \(i,j\), the entry is \(2^e(d+\operatorname{dist}_S(i,j)+e)\). Within one graft it is
   \[
   2^e(d+e)-2\sum_{\ell=1}^{\min(d,e)}2^{e-\ell},
   \]
   since exactly \(2^{e-\ell}\) targets share the source’s first \(\ell\) edges. These integer formulas let the exact spectral comparison run on the seed and depth cells without constructing the expanded tree.
