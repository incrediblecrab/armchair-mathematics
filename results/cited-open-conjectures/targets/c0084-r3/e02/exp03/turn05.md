REPORT:

**No counterexample was found.** For \(J=\{a,b\}\) in the \((6,4,2)\) triangle, the split-detector hypothesis is ruled out through \(\ell(w)=34\). There were **21,788** pairs with \(q_w(x)=0\) and positive defect somewhere in \([x,w]\). Across those pairs, **all 43,600 positive upward reflection images retained both descents**. None retained only \(a\), only \(b\), or neither.

| \(J\) | Max \(\ell(w)\) | Pairs \(x\le w\) in \(M_J\) | Zero bottom, positive witness | Positive images retaining all of \(J\) | Positive images losing a descent |
|---|---:|---:|---:|---:|---:|
| \(a,b\) | 34 | 21,200,919 | 21,788 | 43,600 | 0 |
| \(b,c\) | 32 | 28,809,626 | 15,936 | 31,872 | 0 |
| \(a,c\) | 28 | 20,549,728 | 17,132 | 34,280 | 0 |

**The two kinds of discarded edges do coexist, but not where detection was needed.** For \(J=\{a,b\}\), exactly five zero-bottom pairs through length 34 had both an \(a\)-only and a \(b\)-only upward image. All five had zero defect throughout \([x,w]\). The shortest example is \(x=\texttt{ababab}\), \(w=\texttt{abcababab}\), with \(d_w(x)=\ell(w)=9\). Its complete upward-neighbor list is:

| Actual image \(tx\) | \(D_R(tx)\cap J\) | \(d_w(tx)\) |
|---|---|---:|
| `abcabab` | \(b\) | 9 |
| `bcababa` | \(a\) | 9 |
| `cababab` | \(a,b\) | 9 |

The first \(a,b\) pairs that **did** need detection occurred at top length 19. For \(x=\texttt{babcbabcababab}\), \(w=\texttt{ababcabcababcababab}\), the bottom degree is 19. Of its five upward neighbors, exactly two have degree 20: `babcababcababab` and `bcabcbabcababab`. Both are literal maximal representatives; the sole neighbor losing a descent has degree 19.

The full-group computation used all single-letter deletion products, including nonreduced ones, for reflection edges. It propagated positive witnesses downward through covers **independently** of neighbor detection. At radii 10, 12, and 14, respectively, 32, 68, and 128 pairs needed detection, with no failure for the strongest shared descent set \(C\). The longer two-descent searches tracked the actual reflection image rather than projecting it to its coset maximum; both examples above were also recomputed in their full Bruhat intervals. The evidence supports §1.2 in these ranges, not an unrestricted proof.
