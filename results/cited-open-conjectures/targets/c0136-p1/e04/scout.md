**None of the three tests gives a counterexample.** The separating term in \(I\) and the merge term in \(J\) both cancel at the proposed excess precision. For the plateau-end test, an explicit **four-point witness** rules out the deficit; no partition scan is needed.

| Test | Exact certificate |
|---|---|
| \(I=\langle\tau_2^{12}\tau_4\tau_{52}\rangle_{23}\) | \(5^{13}I\equiv0\pmod{25}\) |
| \(J=\langle\tau_{12}\tau_{50}\tau_2^{12}\rangle_{25}\) | \(5^{14}J\equiv0\pmod{25}\) |
| \(W=\langle\tau_{61}\tau_2^{12}\rangle_{25}\) | \(5^{12}W\equiv4\pmod5\), so \(\nu_5(W)=-12\) |
| \(K=\langle\tau_6^3\tau_{52}\rangle_{23}\) | \(13^3K\equiv1\pmod{13}\), so \(\nu_{13}(D_{23})=3\) using the stated upper bound |

The literature tools are **Liu–Xu’s \(n\)-point function recursion** and the **rooted-forest hook-length formula**. The certificates below are deductions from those tools, not claims that these particular tuples were tabulated in the literature.

### A denominator bound that sees the twelve identical marks

Let \(F_A(t)\) be the ordinary descendant \(n\)-point function on label set \(A\): the coefficient of \(t^g\prod x_i^{a_i}\) is the intersection number in the question. Use the usual unstable conventions \(F_{0,1}=x^{-2}\), \(F_{0,2}=(x+y)^{-1}\). Put \(S_A=\sum_{i\in A}x_i\) and \(U_A=S_A^2e^{-tS_A^3/24}F_A\). In this normalization the Liu–Xu recursion reads
\[
(2t\partial_t+|A|-1)U_A
=S_A\sum_{\{B,C\}:\,B\sqcup C=A}
 e^{-tS_AS_BS_C/8}U_BU_C,\qquad U_{\{i\}}=1,
\]
with unordered, nonempty splits. The exponential follows from \(S_A^3-S_B^3-S_C^3=3S_AS_BS_C\).

Expand over rooted binary trees. Write \(k_v\) for the exponential index at each internal vertex and \(k_0\) for the index from restoring \(e^{tS_A^3/24}\) at the root. Their sum is \(g\). The differential operator gives one denominator per internal vertex,
\[
H_v=\sum_{w\text{ internal in the subtree at }v}(2k_w+1).
\]
Apart from powers of \(2,3\), the numerical denominator therefore divides \(\prod_v H_v\prod_j k_j!\), where \(j\) includes \(0\). For coefficient extraction, set the distinguished large-mark variable to \(1\): homogeneity fixes its exponent, and the remaining factor \(S_A^{-2}\) has integral power-series coefficients.

Put \(N=2g+n-1\). The key divisibility is
\[
\prod_v H_v\prod_j(2k_j)!\ \mid\ N!.
\]
Indeed, take the tree of internal vertices, attach a chain of \(2k_v\) new descendants directly below each \(v\), and add a separate chain of length \(2k_0\). This forest has \(N\) vertices. Its hook product is precisely the left side, so the quotient counts increasing labelings.

Now group decorated trees by permutations of the twelve \(\tau_2\) labels. Each orbit contributes identical target coefficients, and its size has valuation \(\nu_5(12!)=2\): the stabilizer embeds in the automorphism group of a rooted binary tree, a \(2\)-group. Thus each orbit’s denominator exponent at \(5\) is at most
\[
\nu_5(N!)-2-\sum_j\nu_5\big((2k_j)!/k_j!\big).
\]
For \(I\), \(N=59\), giving at most \(13-2=11\). For \(J\), \(N=63\), giving at most \(14-2=12\). This proves both zero residues **for the full integrals**, without assuming any valuation pattern for their DVV terms.

### Isolating the leading residue for \(W\) and \(K\)

For \(W\), \(N=62\), so the orbit bound is \(12\), and it drops to \(11\) if any \(k_j\ge3\), since then \(5\mid(2k_j)!/k_j!\). The thirteen indices sum to \(25\), so the only remaining possibility is twelve \(2\)’s and one \(1\). If the \(1\) is at an internal vertex, write \(s_v\) for the number of internal vertices in the subtree at \(v\). Every hook is \(5s_v\) or \(5s_v-2\), with at least one of the latter. Hence the hook product has valuation at most \(11+\nu_5(12!)=13\), since \(\prod_v s_v\mid12!\). After the orbit factor this gives at most \(11\) again. **Only \(k_v=2\) at every vertex and \(k_0=1\) can contribute to \(5^{12}W\bmod5\).**

For \(K\), \(N=49\) and \(\nu_{13}(49!)=3\). The same hook bound loses at least one factor of \(13\) if any \(k_j\ge7\). Otherwise the factorials are units, and all three hooks must be divisible by \(13\) to contribute. Subtracting the child hooks from each parent hook shows \(13\mid 2k_v+1\) at every vertex. Thus **all three \(k_v=6\), and \(k_0=5\)**.

One coefficient calculation now finishes both cases. Write \(m\) for the number of small marks, \(d=(p-1)/2\) for their common degree, and \(r=k_0\). In the surviving decoration \(k_v=d\), every leaf already supplies \(x_i^d\), and every proper internal vertex supplies \(S_v^{2d+1}\). Consequently every proper internal vertex must contain the distinguished large mark in its subtree: otherwise its factor forces some small exponent above \(d\). The surviving trees are exactly the \(m!\) combs obtained by attaching the small labels one at a time. On each comb \(\prod_v H_v=p^m m!\), so the count cancels the \(m!\) **exactly**, even for \(m=12\). Since both values of \(d\) are even, the scaled residue is
\[
\frac{1}{(8^d d!)^m\,24^r r!}\pmod p.
\]
For \(W\), \((p,d,m,r)=(5,2,12,1)\) gives \(4\). For \(K\), \((13,6,3,5)\) gives \(1\). Thus the genus-25 witness pattern holds, but its merge does not survive in \(J\); the genus-23 four-point witness attains the conjectured exponent rather than contradicting it.
