REPORT:

Every one of the **7,508 nonpacked triples** had strictly larger distance spectral radius than its packed comparator. Redistributing sibling pairs across root branches is therefore ruled out as a source of counterexamples at heights \(4,5,6\). This supports the conjecture within the tested family, not for trees in general.

| Height | Nonpacked triples | \(n\) at closest comparison | Closest triple \(T\) | Packed triple \(C\) | Exact enclosure of \(10^6(\rho(T)-\rho(C))\) |
|---:|---:|---:|---|---|---:|
| 4 | 140 | 90 | \((8,7,7)\) | \((8,8,6)\) | \([609062,609063]\) |
| 5 | 920 | 186 | \((16,15,15)\) | \((16,16,14)\) | \([387010,387011]\) |
| 6 | 6,448 | 378 | \((32,31,31)\) | \((32,32,30)\) | \([235209,235210]\) |

For each tree I used \(x=D^{12}\mathbf1\). Integer cross-multiplication certified that \(\min_v(D_Tx_T)_v/(x_T)_v>\max_v(D_Cx_C)_v/(x_C)_v\) in every comparison. At each height the closest comparison was unique: with just two unexpanded leaves, placing one in each of two branches gave a larger radius than leaving both together. The gap decreased with height but remained strictly positive.

For the specified \(h=5,\ k=17\) case, the closest competitor to \(C=(16,1,0)\) was \(T=(15,2,0)\). Both have 128 vertices, and the exact bounds give
\[
\rho(C)\le \frac{1029181059}{10^6}
<\frac{1032177390}{10^6}\le \rho(T).
\]
