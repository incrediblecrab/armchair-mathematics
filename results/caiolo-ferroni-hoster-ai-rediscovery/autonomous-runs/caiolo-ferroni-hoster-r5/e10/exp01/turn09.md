REPORT:

**No counterexample to Conjecture 7.3.** In ranks five and six, the proposed inequality \(B_iB_j>A B_{ij}\) holds for every projective restriction in the question, over every finite field. The retained set inside the hyperplane can be **arbitrary**; it need not be a basis or a union of coordinate subspaces. Consequently \(g_1^2-4Ag_2>0\) throughout this family. The pair inequality also passed an exhaustive census of **every binary rank-five matroid**, up to simplification. The general pair inequality remains promising, but a natural pointwise proof is false.

**Exact binary results.** Write \(M_{ij}=B_iB_j-A B_{ij}\) and \(D=g_1^2-4Ag_2\). The second column below bounds the margin for *arbitrary* retained sets at infinity. The last two columns give attained minima over the narrower family of spanning coordinate unions at infinity: 20 coordinate-permutation orbits in rank five and 180 in rank six.

| \((r,i,j)\) | Certified lower bound on \(M_{ij}/A\), arbitrary infinity | Minimum \(M_{ij}\), coordinate unions | Minimum \(D\), coordinate unions |
|---|---:|---:|---:|
| \((5,1,3)\) | \(1015/6\) | \(208752\) | \(3909268\) |
| \((6,1,3)\) | \(437179/84\) | \(237804960\) | \(4604360272\) |
| \((6,1,4)\) | \(7166/3\) | \(93034860\) | \(4604360272\) |
| \((6,2,4)\) | \(45632/3\) | \(204972560\) | \(4604360272\) |

All minima in the last two columns occur when only a basis is retained at infinity. Its gamma vector is \((422,2266,726)\) in rank five and \((11586,91888,82838)\) in rank six. Direct Möbius inversion on the full restriction lattices independently recovered these values.

**Weighted-flag argument.** In fact, for \(q\ge3\) the pair inequality in this family holds in **every rank**, for all \(1\le i<j<r\). Here is the count and the bound. Put \(d=r-1\), \(Q=1/q\), \(p_m=\prod_{a=1}^m(1-Q^a)\), and \(P_m=\prod_{a=1}^m(q^a-1)\). Let \(K\) range over flats of the restriction at infinity, with \(k=\operatorname{rk}K\). For \(J=T\cap(k,r)=\{j_1<\cdots<j_s\}\), set \(j_{s+1}=r\). Then
\[
B_T=\sum_K P_{d-k}\,B_{T\cap[1,k-1]}([0,K])
             \prod_{\ell=1}^s p_{j_{\ell+1}-j_\ell}^{-1}.
\]
The product is \(1\) when \(J\) is empty. This follows by splitting a flag at its first affine flat: inside an affine \(h\)-flat, summing the affine Möbius entries over subflats whose directions contain a fixed \(k\)-space gives \(\prod_{a=1}^{h-k}(1-q^a)\). The remaining affine intervals are projective intervals of directions. In particular, with \(a(K)=|\mu(0,K)|\) and \(V_k=P_{d-k}\sum_{\mathrm{rk}K=k}a(K)\), one has \(A=\sum_kV_k\) and \(V_0=P_d\).

For an explicit uniform bound, take \(L\le\inf_m p_m\), set \(\delta=L^{-1}-1\), and use \(e_i=\delta\) except that \(e_1\) may be reduced to \(\min(\delta,Q/(1-Q))\). The split count gives
\[
\frac{M_{ij}}{A P_d/p_{r-j}}
\;\ge\;
\frac{Q^{j-i+1}}{p_{j-i}}
-
Q^j e_i\,\frac{1-L}{L^2}
       \left(\frac1{1-Q}+Q\right). \tag{1}
\]
To see where the slack comes from, put \(b=B_i/A\), \(u=1/p_{r-j}\). In \(M_{ij}/A=bB_j-B_{ij}\), subtract the zero \(u(bA-B_i)\). Ranks \(i\le k<j\) now cancel exactly. Ranks \(k<i\) contribute \(u(p_{r-i}^{-1}-p_{j-i}^{-1})V_k\); keeping just \(k=0\) gives the positive term in (1). For \(k\ge j\), the only negative terms left after dropping nonnegative flag entries are bounded by \((u-1)(b-1)V_k\) and the local two-ascent flag entry weighted by \(P_{d-k}\); the latter occurs only for \(k>j\). Deletion monotonicity of the flag entries bounds them by those of the full projective geometry. Explicitly, \(V_k/P_d\le Q^k/p_k\), \(b-1\le e_i/L\), and the full rank-\(k\) two-ascent entry divided by \(q^{\binom{k}{2}}\) is at most \(e_i\delta\), by the Gaussian flag formula. Summing the two geometric tails gives (1).

For \(q\ge4\), \(L=2/3\) works: after division by \(Q^j\), the penalty in (1) is at most \(19/32\), while the positive term is at least \(1\). For \(q=3\), take \(L=5/9\) (multiply the first three factors and bound the remaining product by one minus its tail sum). For \(i=1\) the penalty is at most \(33/25<3/2\); for \(i\ge2\) it is at most \(264/125<3\). These are strict bounds. For \(q=2\) in the two target ranks, retaining the rank totals instead of summing geometric tails gives the first numeric column above: the computation bounded each Whitney number at fixed infinity-set size by deletion–contraction, using that \(n\) other points project to between \(\lceil n/2\rceil\) and \(\min(n,2^{d-1}-1)\) distinct points. No infinity-set sizes were left unresolved.

**What survives beyond this family.** The binary rank-five census covered \(1326\) spanning \(\mathrm{GL}(5,2)\)-orbits, accounting for \(2{,}146{,}500{,}544\) spanning subsets of the 31 projective points. All six proper rank pairs passed. For the required pair \((1,3)\), the exact minimum of \(B_1B_3/(A B_{13})\) was \(31/28\), attained at the full projective geometry. The minimum \(D\) was \(420\), attained at a basis.

The averaging in the hypothesis matters. For a reproducible obstruction to a termwise proof, take the binary columns encoded by the integers
\[
1,5,10,13,16,17,21,26,29
\]
in five-bit coordinates. Here \((A,B_1,B_3,B_{13})=(16,65,88,246)\). At the point \(F=\{16\}\), the upper interval has \(|\mu(F,1)|=1\) and local rank-two cut count \(6\), **larger** than the global normalized count \(B_3/A=11/2\). Yet the aggregate margin is \(65\cdot88-16\cdot246=1784>0\). In 20 rank-five binary orbits, both the lower-flat and upper-flat termwise arguments fail on the same matroid. This rules out those proof strategies, not the pair inequality or the conjecture.
