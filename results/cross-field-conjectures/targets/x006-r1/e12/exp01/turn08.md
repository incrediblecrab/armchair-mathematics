REPORT:

**The hypothesis is ruled out for the entire proposed family.** Let \(\mathcal A=\{(sx,sy,s,s):s=\pm1,\ x,y\in\{0,1,2,5\}\}\). For every \(W,V\in\mathcal A^*\) and either sign of the exceptional column \(c\), there is a single recipient map for \(WcV\) that is exact TPROP1 at every prefix **for all four exceptional magnitudes simultaneously**. Neither \(W\) nor \(V\) has a length bound.

The exact calculation kept the pool agents labeled. For a fixed history and row, let \(d,r\) be the deficit and best repair ignoring \(c\), and let \(b=\max(0,s(1-4\mathbf1_{\rm owns\ c}))\). With an additional repair of size \(k\) available, the worst corrected deficit over all exceptional magnitudes \(q\ge0\) is
\[
p(k)=d-(4-b)\max(r,k).
\]
The maximum occurs at \(q=\max(r,k)\) if \(c\) is repair-eligible and at \(q=0\) otherwise. Thus \(p(0)\le0\) tests uniform fairness, including equality. An ordinary item with deficit increment \(z\) and eligible repair \(h\) updates the profile by \(p'(k)=z+p(\max(k,h))\), preserving componentwise dominance.

An independent integer verifier checked the initial state and the following finite closure. On every transition, **each** target state had a fair labeled successor from the source frontier componentwise no larger than that target state.

| Transition | Edges checked | Target-state witnesses |
|---|---:|---:|
| Ordinary prefix | 5,376 | 19,362 |
| Insert \(c\), either sign | 336 | 8,310 |
| Ordinary continuation after \(c\) | 29,248 | 256,577 |

The library had 168 ordinary and 914 post-exception reference frontiers. Of the continuation edges, 5,476 used an ordinary target and 23,772 used a post-exception target. Closure among those targets, rather than a requirement to re-enter an ordinary reference, is what certifies arbitrarily long continuations. Certificate SHA-256: `0b9c94d7c00dddd61c07e6a4de8062e51c5e1f9476613f66a796bbde6de21671`.

There is no candidate counterexample in this family. Unrestricted existence and polynomial-time computability remain open.
