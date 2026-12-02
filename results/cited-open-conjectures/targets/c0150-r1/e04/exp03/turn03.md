REPORT:

**No counterexample occurs in either de Bruijn family.** Matching short windows gives exact agreement through the \(y^{k-1}\) layer, but at \(y=1\) every nonisomorphic pair separates at \(q=3\) modulo \(998244353\). The evaluation at \(q=243\) independently separates every pair.

| \(k\) | Vertices | Distinct unrooted trees | Pairs tested | Pairs still tied at \(y^k\) | Full ties |
|---:|---:|---:|---:|---:|---:|
| 4 | 57 | 16 | 120 | 16 | 0 |
| 5 | 108 | 2,048 | 2,096,128 | 15,872 | 0 |

For the separation certificate, write \(S_T=\operatorname{ps}(X_T)\). For each family I computed \(\prod_{T<T'}(S_T(q)-S_{T'}(q))^2\) over all unordered pairs after canonical unrooted-tree deduplication. At \(q=(3,243)\), the residues were **\((557382028,834348629)\)** for \(k=4\) and **\((944926791,721866644)\)** for \(k=5\). These are evaluations of the stable rational function, not color truncations: a forced interval with \(a\) middle-rooted and \(b\) end-rooted blocks contributes \(L(B_0^aB_1^b)\), where \(B_i\) is the corresponding root-fixed coloring polynomial and \(L(z^j)=(1-q^j)^{-1}\). All denominators through \(j=108\) were invertible, so each nonzero product certifies inequality for every pair it covers.

The layer ties are genuine: exact integer counts of interval types gave one class at every degree below \(k\), then 6 classes at degree 4 and 153 at degree 5 in the respective families. The closest order-108 example was `000001101000100111011111001010110000` versus `000001101010011111011100100010110000`. Their marked coefficients agree formally through \(y^9\), yet their full \(q=3\) residues are \(494333148\) and \(593550258\), respectively. Thus the proposed cancellation works for short runs but does not refute Conjecture 2.11 at either tested order.
