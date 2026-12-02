REPORT:
**The one-detector hypothesis is confirmed, but the family gives no counterexample.** For every \(m=3,\ldots,12\), I enumerated all \((4m)^2\) left reflections to compute each degree. The counts at \(x\) were:

| Upward neighbors in \(I_w\) | All | In \(M_J\) |
|---|---:|---:|
| Defect \(0\) | \(2m-2\) | \(1\) |
| Defect \(1\) | \(4m\) | \(1\) |

All \(4m\) positive neighbors were covers. Their labels exchanged \(i\in\{2m+1,2m+2\}\) with \(j\in[3m+1,4m]\), in either sign convention. Only the ordinary value swap \(y=(2m+2,3m+1)x\) retained \(J=S\setminus\{s_{2m}\}\). At \(m=3\), an independent full-group Bruhat comparison gave \(d_w(x)=\ell(w)=134\) and \(d_w((8,10)x)=135\).

**The survivor has an exact certificate for every \(m\ge3\).** Write \(a=2m+1,\ b=2m+2,\ c=3m+1\), and use \(x=-h,\ w=-u\). Comparing the sorted first \(2m\) letters of \(p\) with those of \(u\) gives \(u\le p\) exactly when at most \(m\) of those letters lie in \([1,2m]\) and not all lie in \([1,3m]\). At \(h\), exactly \(m^2\) reflection labels violate the first cut: exchange one of the \(m\) outside letters for one of the \(m\) positive holes. Just one further label violates the second cut: the signed swap turning \(-a,-b\) into \(+b,+a\).

The ordinary swap \((b,c)\) replaces \(-b\) by \(-c\) in the first block and \(c\) by \(b\) in the tail. Both blocks stay sorted, and the first block strictly decreases in signed order, so \(x<y\le w\) and \(y\in M_J\). At \(-y\) the same \(m^2\) labels violate the first cut. To pass that cut but fail the second would require **every** value in \([a,3m]\) to occur positively. A single reflection would have to exchange absolute values \(c\) and \(b\) to restore the missing \(b\), leaving \(-a\) untouched. Thus there is no further missing label.

Consequently \(d_w(x)=\ell(w)=15m^2-1\), whereas \(d_w(y)=15m^2\). The quadratic budget grows, but its one-label difference persists: this family supports the statement without settling it in general.
