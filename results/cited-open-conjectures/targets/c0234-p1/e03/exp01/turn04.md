REPORT:

**No counterexample.** The exhaustive half-shear test gives exactly **352,506** length-22 cycles through the fixed zero edge of \(D(18,8)\) and **1,044,736** through the zero edge of \(D(18,9)\). Direct replay under equation (1) gives 22 distinct vertices in both fields, at both \(k=18\) and \(k=17\). Thus all four graphs have girth exactly 22 by the paper’s lower bound.

| \(q\) | Normalized parameter sets | Ordered factorizations | Factorizations peeling to 11 legal shears | Legal words before normalization |
|---:|---:|---:|---:|---:|
| 8 | 28,672 | 19,556 | 7,194 | 352,506 |
| 9 | 52,488 | 37,246 | 16,324 | 1,044,736 |

For the census, scaling the left and right increments uniquely normalizes \(c=C/X\) to be monic and \(b=h=g\), giving orbits of size \((q-1)^2\). With \(Y=X^2\), I enumerated every monic quartic \(c\) and every monic degree-five \(P\) with \(P(0)\ne0\). Writing \(H=Yc(Y)(Y^5-c(Y))\), a split exists precisely when \(H\bmod P=r\) is a nonzero scalar: then \(g=-1/r\), \(A=P/P(0)\), and \(D=(1+gH)/A\). I retained only matrices peeling to the identity with every increment nonzero. Each retained word has a unique closing tail, since \(C\ne0\) determines \(h\) in \(B+hC=bX^{11}\).

**Rebuildable certificates.** For \(\mathbb F_8\), digits encode binary polynomial coefficients modulo \(\alpha^3+\alpha+1\). For \(\mathbb F_9\), digit \(a+3b\) denotes \(a+b\alpha\), with \(\alpha^2=-1\). Start at the zero edge and read the full word as alternating left and right color increments. Keep the opposite vertex fixed and solve (1) in increasing coordinate order.

| \(q\) | First 11 increments | Closing 11 increments | \(h\) |
|---:|---|---|---:|
| 8 | `63532514111` | `11416335363` | 6 |
| 9 | `56144665733` | `65732582374` | 8 |

The same factor-and-peel test found witnesses at every additional half-length tried: \(n=13,15,19,21,23,25,27,29,31\) over \(\mathbb F_8\), and \(n=13,17,19,20,23,25,29,31,32\) over \(\mathbb F_9\). Each replay returned to the zero edge with exactly \(2n\) distinct vertices at both \(k=2n-4\) and \(k=2n-5\). For an explicit **even** example, at \((q,n)=(9,20)\) use `32753526136326353163` followed by its termwise field negative. This gives girth 40 at \(k=35,36\).

The closing-tail criterion looks promising as an exact counting method. As a route to a counterexample, these parameters are ruled out: both fields had thousands of normalized survivors at \(n=11\), and every subsequent search found a cycle of the conjectured length. Only the \(n=11\) counts were exhaustive; the evidence favors the conjecture but does not prove it in general.
