REPORT:

**No counterexample in finite simply-laced type.** The exchange preserves the exact degree: if \(q_w(x)=0\) and \(y=s_\lambda x\) loses \(j\in J\), then \(d_w(s_{\lambda-\gamma}x)=d_w(y)\), where \(\gamma=-x\alpha_j\). The rank-three computation, together with Proposition 4.1, certifies this for every finite simply-laced Weyl group. It does not settle §1.2 in other types.

I enumerated every right-\(j\)-stable lower ideal \(I\) in \(S_4\) and \(S_3\times S_2\) by taking all unions of principal ideals whose tops have right descent \(j\). For each exchange containing the full hexagon, I counted degrees using all transpositions within the factors. The **purity filter** retains a configuration precisely when every maximal element of \(I\) above the base \(u\) has length \(d_I(u)\). Proposition 4.1 makes this necessary when \(q_w(x)=0\).

| Flat | Exchanges before filter | Degree drops before filter | Exchanges after purity filter | \(d_I(y')-d_I(y)\) after filter |
|---|---:|---:|---:|---|
| \(A_3\) | 170 | 10 | 60 | 0 in all 60 |
| \(A_2\times A_1\) | 10 | 0 | 6 | 0 in all 6 |

The filter matters. For example, take \(I=[e,3241]\cup[e,4312]\) in \(S_4\) (mask `0x5df7ff`, bit 0 at `1234`, lexicographic order). With \(j=1\), \(u=2134\), \(y=(13)u=2314\), and \(y'=(23)u=3124\), the degrees are **\(5,6,5\)**. Both tops lie above \(u\), but their lengths are 4 and 5. This is a failed exchange in a lower ideal, **not** a possible slice at a neutral base.

**Why the local equality suffices.** Put \(\beta=\lambda-\gamma=y\alpha_j\). The hexagon lies below \(w\): its top is \(ys_j\le w\), since \((ys_j)^{-1}\beta=-\alpha_j\) and \((ys_j)^{-1}\gamma=-x^{-1}\lambda\) are negative. Thus its three reflection labels contribute equally at \(y\) and \(y'\). Every outside label belongs to exactly one rank-three flat with this plane. In that flat’s coset \(Hx_0\), right multiplication by \(s_j\) becomes an **intrinsic simple reflection**: \(x_0\alpha_j\) is a positive subsystem root, and a decomposition into positive roots would pull back under \(x_0^{-1}\) to one of the ambient simple root \(\alpha_j\). The enumeration therefore applies to the actual slice. Purity forces equality in each flat, so summing the outside-label counts gives \(d_w(y')=d_w(y)\).

The direct scans agreed: all **34,024** positive lost-\(j\) exchanges in the specified \(D_8\) family, **4,572** in the \(E_8/D_7\) scan, and **1,056** at \(w_0s_1s_8\) had defect pair \((1,1)\).

Finally, \(x^{-1}\beta=x^{-1}\lambda+\alpha_j>0\), so the replacement is still an upward reflection product **of \(x\) itself**. Its label has strictly smaller height. Starting with a positive neighbor supplied by ordinary finite-type Lookup, repeated exchange must therefore reach a positive neighbor in \(M_J\). This establishes the assertion in the tested type class, rather than only failing to find a counterexample there.
