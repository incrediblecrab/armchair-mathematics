REPORT:

**No counterexample was found.** For \(n=m^2\) and \(k=2m+\lfloor m^{5/6}\rfloor\), I tested every \(m=36,\ldots,100\), plus \(104,108,112\). Exact two-site occupation bounds, propagated inward with \(L\) from radius \(\lceil\log_2 n\rceil\), gave strictly positive lower bounds for all **12,672 entries** across the 68 stencils, including the inputs. No sign required Gessel reconstruction.

Writing \(q_j(k)=a_{k-1}a_{k+1}/a_k^2\) for \(a=L^jP_n\), the central ratio decreased strictly at every tested step. Its first crossing below \(3/8\) was:

| \(m\) | First depth \(j\) with \(q_j(k)<3/8\) |
|---|---:|
| 36–40 | 5 |
| 41–86 | 6 |
| 87–100, 104, 108, 112 | 7 |

At the starting site \((n,k)=(1296,91)\), the exact enclosures were \(10^{12}q_4(91)\in[579641503449,579641507096]\) and \(10^{12}q_5(91)\in[336157005911,336157030753]\). At the largest site, \((12544,275)\), \(10^{12}q_7(275)\in[210560635884,210560635885]\).

The crossings exclude **813 distinct \((n,i)\) sites** from being negative in a row’s first failing iterate: while the row remains nonnegative, \(q\le3/8\) gives \(q'\le(q/(1-q))^2\le9/25<3/8\). This flank is therefore ruled out at the certified sites. The evidence favors Conjecture 1.2 locally; it does not certify the untested sites or any whole row in this range.
