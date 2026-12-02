REPORT:
**No counterexample exists in any of the three rank-7 families tested.** Every admissible integer parameter choice gives a dual Chow polynomial with six distinct negative zeros. The 66,900 sampled parameter tuples all had positive cubic discriminant; an exact sign certificate extends the result to all parameters in these families. This rules out the proposed counterexample mechanism, not a counterexample to Conjecture 7.3 elsewhere.

Write \(T_c\) for truncation to rank \(c\) and \(D_{k,n}=(U_{2,n})^{\oplus k}\). From the 64 flag counts \(\alpha(A)\), \(A\subseteq[6]\), I computed \(\beta(B)=\sum_{A\subseteq B}(-1)^{|B|-|A|}\alpha(A)\). Theorem 4.9 then gives the cubic
\[
G(t)=\sum_{\substack{S\subseteq[5]\\S\ \mathrm{stable}}}\beta([6]\setminus S)t^{|S|},
\qquad H^*(x)=(1+x)^6G\!\left(\frac{x}{(1+x)^2}\right).
\]

**Exact certificate.** Expand \(G\) in the parameter variables in the shifted binomial basis:
\[
G_{\mathbf b+\mathbf z}(t)=\sum_{\mathbf j} C_{\mathbf j}(t)\prod_i\binom{z_i}{j_i},
\qquad C_{\mathbf j}(t)=(\Delta^{\mathbf j}G)_{\mathbf b}(t),
\]
where \(\Delta\) denotes forward differences. The table gives extrema over the nonzero \(C=C_{\mathbf j}\); the constant-index row is nonzero in each case. Parameters are ordered as they appear in the matroid expression, and \(\mathbf b\) is their componentwise minimum.

| Matroid | \(\mathbf b\) | Degree bounds | Nonzero rows | \(\min C(0)\) | \(\max 216C(-1/6)\) | \(\min C(-1)\) | \(\min [t^3]C\) |
|---|---|---|---:|---:|---:|---:|---:|
| \(T_7(U_{4,m}\oplus U_{5,n})\) | \((4,5)\) | \((3,4)\) | 19 | 1 | −517 | 113 | 61 |
| \(T_7(D_{k,n})\) | \((4,2)\) | \((6,6)\) | 46 | 7 | −1121 | 1909 | 1385 |
| \(T_7(T_4(D_{k,n})\oplus T_5(D_{\ell,m}))\) | \((2,2,3,2)\) | \((3,3,4,4)\) | 312 | 32 | −16544 | 3564 | 1680 |

The degree bounds make the finite differences exhaustive. For the uniform blocks, a chain visits proper subsets of sizes at most 3 and 4, respectively; reaching a block top adds no choice. For \(k\) equal lines, a chain activating \(j\) lines and visiting rank one on \(h\) of them contributes a parameter factor \(\binom{k}{j}n^h\), with \(h\le j\). At most six lines activate below the overall top, or three and four below the respective branch tops. The flag counts use all coordinatewise rank splits in each direct sum, dropping trailing top ranks in each truncated factor.

For every admissible parameter tuple the binomial weights are nonnegative, and the constant-index weight is one. Thus \(G\) has signs **\( -, +, -, +\)** at \(-\infty,-1,-1/6,0\), respectively. This isolates three distinct negative roots without numerical approximation. Each such root \(t\) gives two distinct negative roots of \(H^*\): the solutions of \(x/(1+x)^2=t\) have product \(1\) and sum \(1/t-2<-2\).
