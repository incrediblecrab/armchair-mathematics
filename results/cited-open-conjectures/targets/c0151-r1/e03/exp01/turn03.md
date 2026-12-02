REPORT:

Every independent-cell blow-up of the switched \(4\times4\) rook graph satisfies (3), including arbitrary asymmetric cell sizes. The exact support computation rules out this family as a source of counterexamples; it does not settle (3) for general graphs.

Normalize the cell weights to sum to one. With \(B\) the support adjacency matrix and \(W=\operatorname{diag}(w)\), let \(P(w)\) be the sum of squares of the positive eigenvalues of \(\sqrt W B\sqrt W\). For an integer blow-up this is exactly \(s^+/n^2\): the remaining adjacency eigenvalues are zero. The core has 32 triangles and no \(K_4\), so a violation on a support containing a triangle requires \(P(w)>4/9\).

At a simplex maximum with \(P(w)>4/9\), every occupied cell has \((Bw)_i\ge P(w)>4/9\). Indeed, removing mass \(\varepsilon\) from that cell and using negative-eigenvalue interlacing gives \(P(w)\le(1-\varepsilon)^2P(w)+2\varepsilon(Bw)_i\). Summing the degree condition gives \(4|S|/9<6\), since the core is 6-regular. Thus only supports of size at most 13 can contain a violating maximizer.

The 65,398 nonempty supports of those sizes form **522 automorphism orbits**. Of these, 96 were triangle-free and 381 admitted an independent set meeting every triangle, so the triangle-free and budget-\(1+2\) bounds apply. Another 38 had exact max-min weighted degree at most \(3/7<4/9\), certified by rational primal and dual weights. The remaining seven all had max-min degree \(1/2\).

For those seven, the following are certified **upper bounds**, not claimed maxima, on \(w^\top Bw\) subject to \(Bw\ge(4/9)\mathbf1\). Bit \(4r+c\) represents cell \((r,c)\), indexed from zero.

| Support mask | `0x1db8` | `0x1db9` | `0x1dbe` | `0x1ff1` | `0x1ff8` | `0x1ff9` | `0x7bed` |
|---|---:|---:|---:|---:|---:|---:|---:|
| Density bound | \(29/54\) | \(29/54\) | \(43/81\) | \(14/27\) | \(85/162\) | \(169/324\) | \(14/27\) |

The density certificates used products of the nonnegative forms \(w_i\) and \(9(Bw)_i-4\sum_jw_j\). After adding nonnegative rational multiples of these products to \(w^\top Bw\), every coefficient in the basis \(w_i^2,\,2w_iw_j\ (i<j)\) was checked exactly against the reported upper bound. Those basis terms sum to one. Since the core is 4-colorable, Ando–Lin now gives, on every surviving region,
\[
P(w)\le \tfrac34 w^\top Bw\le \tfrac34\cdot\tfrac{29}{54}
=\tfrac{29}{72}<\tfrac49.
\]
This contradicts the necessary condition for a violating maximum.

The threshold itself is sharp: putting \(t\ge1\) vertices in each of cells \(1,2,3\) and none elsewhere gives \(K_{t,t,t}\). Its only positive eigenvalue is \(2t\), so \(s^+=4t^2=(4/9)n^2\): equality, not a counterexample.
