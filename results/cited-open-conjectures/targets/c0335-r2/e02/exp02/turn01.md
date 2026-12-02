REPORT:

**No counterexample.** Deleting one leaf from each half gives a strictly larger distance spectral radius than deleting two siblings, for every admissible height \(h\ge2\). The gap tends to zero from above. At \(h=1\) the split deletion gives \(P_4\), of maximum degree two, so it is not a fixed-\(\Delta=3\) comparison.

Let \(F_h\) be two full height-\(h\) binary trees joined at their roots. Choose a peripheral leaf \(i\), its sibling \(s\), and its mirror image \(t\) in the opposite half. Put \(C=F_h-\{i,s\}\) and \(T=F_h-\{i,t\}\). Both have \(n=2^{h+2}-4\) vertices. Rooting \(C\) at the intact half’s root and ordering the damaged branch first gives the paper’s consecutively filled complete tree.

**Explicit integer certificate.** At \(h=2\), \(n=12\), the shortest-path distance matrices give
\[
\rho(C)\ \le\
\max_v\frac{(D_C^3\mathbf1)_v}{(D_C^2\mathbf1)_v}
=\frac{42473}{1271}
<\frac{67}{2}
=\min_v\frac{(D_T^2\mathbf1)_v}{(D_T\mathbf1)_v}
\ \le\ \rho(T).
\]
Thus the first admissible case separates without approximating either eigenvalue.

**Exact sign for every height.** Write \(D=D(F_h)\), \(\nu=\rho(F_h)\), and \(R(x)=(xI-D)^{-1}\). For a deleted pair \(P=\{a,b\}\), put \(v_P=(e_a+e_b)/\sqrt2\) and \(f_P(x)=v_P^\top R(x)v_P\). At \(x=\rho(F_h-P)\), pad the pruned tree’s Perron vector with zeros on \(P\). Applying \(xI-D\) gives a nonzero multiple of \(v_P\): the two residual entries agree by the symmetry exchanging the deleted leaves. Hence \(f_P(x)=0\).

Ground the edge midpoint as proposed. Let \(K=L_0^{-1}\) be the matrix of shared root-path lengths, \(d\) the midpoint-depth vector, and \(G=(L_0+2I/x)^{-1}\). Then \(D=\mathbf1d^\top+d\mathbf1^\top-2K\), so \(D\) is negative definite on \(\mathbf1^\perp\) and \(R\) has no pole on \((0,\nu)\). The rank-two correction from \((xI+2K)^{-1}\) to \(R(x)\) is constant on peripheral leaf pairs by symmetry. Since \((xI+2K)^{-1}=I/x-2G/x^2\), subtraction gives the exact certificate
\[
f_{\{i,t\}}(x)-f_{\{i,s\}}(x)
=\frac{2}{x^2}(G_{is}-G_{it})
=\frac{2G_{is}}{x^2}>0.
\]
Grounding disconnects the halves, so \(G_{it}=0\); the inverse is strictly positive within either connected half. At \(x=\rho(C)\) the split-pair function is therefore positive. Its derivative is \(-\|R(x)v_{\{i,t\}}\|^2<0\), so its zero \(\rho(T)\) lies strictly to the right.

**Gap trend.** With \(N=|F_h|=2^{h+2}-2\), the proposed scale also holds:
\[
\rho(T)-\rho(C)\sim \frac{4(h-\tfrac12)}{N}\sim h\,2^{-h}.
\]
Indeed, \(\|K\|=O(N)\) by its row sums, and \(\|d-h\mathbf1\|_2=O(\sqrt N)\) by the binary level counts. Thus \(D=2h\mathbf1\mathbf1^\top+O(N)\) in operator norm. Both pruned radii are asymptotic to \(\nu\sim2hN\), and the full unit Perron vector has peripheral entry \((1+O(1/h))/\sqrt N\) by projection onto \(\mathbf1^\perp\) and leaf symmetry. Each \(f_P\) therefore has pole residue \(\alpha\sim2/N\); its remaining spectral terms sum to \((1+O(1/h))/x\) near the two zeros. Consequently both zeros lie \((1+o(1))\alpha\nu\) below the pole, and \(-f'_P\sim1/(\alpha\nu^2)\) between them. Finally, \(0\preceq K-G\preceq(2\|K\|/x)K\) gives \(G_{is}=K_{is}+O(1)=h-\tfrac12+O(1)\). Applying the mean-value theorem to the exact certificate yields the stated gap. This rules out the split-deletion family, not counterexamples elsewhere.
