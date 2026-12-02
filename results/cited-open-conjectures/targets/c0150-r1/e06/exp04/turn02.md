REPORT:

No counterexample occurs among the **1,260 nonisomorphic pairs of 65-vertex trees** in this trade. Every pair agrees on the contributions from colorings with one or two sources. Every pair differs both on the three-source contribution and on the full stable principal specialization.

I tested all \(\binom96(6!/48)=1{,}260\) assignments up to symmetry. The certificate below uses \(p=998244353\) and \(\Delta=\prod_{\{T,T'\}}(F_T-F_{T'})^2\bmod p\), where \(F\) is the indicated contribution. The full value was computed by the rooted coloring recurrence \(B_T=z\prod_U(S_U-B_U)\), \(S_T=L(B_T)\), with \(L(z^j)=(1-q^j)^{-1}\). All denominators through \(j=65\) were invertible at both points.

| \(q\bmod p\) | One-source ties | Two-source ties | Three-source \(\Delta\) | Full \(\Delta\) |
|---:|---:|---:|---:|---:|
| 3 | 1,260 | 1,260 | 935666355 | 895622809 |
| 243 | 1,260 | 1,260 | 673476994 | 649936203 |

The low-source agreement has a structural explanation. Orient each edge from the smaller color to the larger. A limb containing no source must point outward from its bin, so at bin color \(c\) its contribution is \(q^{5c}\) times a factor depending only on the rooted limb type. With at most two source-containing limbs, their labels and whether they share a bin suffice to match placements across the trade; the remaining limb-type factors have the same product. Three limbs can instead occupy a triple present on only one side.

Thus the proposed cancellation works, but **three sources already separate every pair**. The nonzero full product at \(q=3\) alone excludes the entire tested family as counterexamples; it does not settle Conjecture 2.11.
