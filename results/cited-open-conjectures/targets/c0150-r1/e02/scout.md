I know of no counterexample to Conjecture 2.11 from the older literature. **The proposed 47-vertex seed is not a counterexample:** at \(y=1\), the first differing coefficient is \([q^{23}]\), where \(SS|DD\) exceeds \(SD|SD\) by exactly **8**. This rules out the seed, not the other markings or the conjecture.

1. **Grafting at deletion-equivalent vertices.** The reconstruction-literature term is *pseudosimilar vertices*: their vertex-deleted graphs are isomorphic, but no automorphism exchanges them. Godsil and Kocay studied constructions of such pairs. Schwenk’s *Almost all trees are cospectral* (1973) supplies the related rooted-limb replacement technique. The distinction matters: for a bridge from \(u\in H\) to \(g\in G\), the adjacency characteristic polynomial is \(\phi_H\phi_G-\phi_{H-u}\phi_{G-g}\). Thus **every** graft in hypothesis 1 ties spectrally; that test cannot select promising grafts. For the three-copy construction there is also a cheap inequivalence certificate: if \((R,x)\not\cong(R,y)\), an automorphism taking \(u\) to \(v\) is impossible. It would have to match the unique smaller deletion components, including their attachment vertices.
2. **Cospectral cores with leaves.** The construction is the Frucht–Harary *corona* \(T\circ\overline{K_r}\). The useful finer invariant is the component-partition count from Stanley’s power-sum expansion (1995), also encoded by Noble and Welsh’s \(U\)-polynomial (1999). For each core, tabulate \(N_T(\lambda)\), the number of edge subsets with component sizes \(\lambda\). For a pair of cores, subtract these integer tables **before** trying any \(r\). The support of the difference gives precisely the requested unmatched partitions; the same signed table works for every \(r\) by substituting \(\prod_{j\in\lambda}W_j(r)\). Cospectrality guarantees zero entries for \(\lambda=(2^k,1^{m-2k})\), but a zero entry for any other partition is equally useful.
3. **Marked binary tips.** Pólya’s orbit enumeration and the Aho–Hopcroft–Ullman rooted-tree isomorphism algorithm give complementary tools: generate markings as unordered child pairs, then classify their small subsets. On a perfect binary tree a pair orbit is determined by its lowest-common-ancestor depth. A triple orbit is determined by two depths: the common ancestor of all three, and the common ancestor of the closest pair. Thus the proposed grouping needs only two small histograms, without enumerating automorphisms. Keep the depths: suppressing unary paths in the subtree spanned by the tips would lose orbit information.

**Exact seed calculation.** Write \(A_i,B_i\) for the stable coloring sums of one \(S,D\) block, respectively, when its parent has color \(i\). Directly from proper coloring, the message of a rooted block \(L\) is
\[
M_L(i)=\sum_{d\ne i}q^d\prod_{C\text{ child block}}M_C(d).
\]
Both blocks have minimum weight at least 5. Before excluding the parent color, the recurrence gives weight-5 counts by block-root color \(d=0,1,2\) of \((1,2,1)\) for \(S\) and \((0,1,0)\) for \(D\); larger root colors contribute none. Excluding \(d=i\) therefore gives
\[
[q^5](A_0,A_1,A_2)=(3,2,3),\qquad
[q^5](B_0,B_1,B_2)=(1,0,1).
\]

Now fix the whole-tree root color \(c\) and sum over its two child colors. Pairing the terms with child colors \(i,j\) and \(j,i\) gives the exact difference
\[
\operatorname{ps}(X_{SS|DD})-\operatorname{ps}(X_{SD|SD})
=\sum_c\ \sum_{\substack{i<j\\i,j\ne c}}
q^{c+i+j}(A_iB_j-A_jB_i)^2.
\]
The square starts in degree at least 20, and the three distinct colors have sum at least 3. In degree 23 only \(\{c,i,j\}=\{0,1,2\}\) contributes. The displayed weight-5 rows give the three contributions \((-2)^2,0^2,2^2\), proving the difference of 8 **at the required specialization \(y=1\)**.
