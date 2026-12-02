REPORT:

**No counterexample occurs in the proposed family.** The 48 three-block and 224 four-block inputs using both \(c\) and \(d\) gave 154 distinct maximal tops and 21,304 comparable maximal pairs \((x,w)\). Of the 12,240 pairs with \(q_w(x)=0\), exactly 412 had positive defect somewhere above \(x\). **All 412 had a positive upward reflection neighbor retaining both descents.** In 404 cases such a neighbor was a cover; in the other eight the shortest eligible positive edge had length difference three.

The proposed mechanism did not occur: filtering discarded positive neighbors in 164 pairs, but **no pair had both a \(c\)-only and a \(d\)-only positive neighbor**. The table counts pairs by their exact positive-neighbor profile. No positive neighbor retained neither descent in these 412 pairs.

| Number retaining both | 0 singleton neighbors | 1 \(c\)-only | 1 \(d\)-only | 2 \(c\)-only | 2 \(d\)-only |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 32 | 32 | 0 | 0 |
| 2 | 240 | 0 | 0 | 20 | 20 |
| 3 | 0 | 30 | 30 | 0 | 0 |
| 4 | 8 | 0 | 0 | 0 | 0 |

**An example where checking only eligible covers gives the wrong answer:** take blocks `abc, abc, abc, abd`. Their coset maximum is \(w=(abc)^4d\), with \(\ell(w)=d_w(w)=13\). Take \(x=\texttt{bcacd}\), with \(\ell(x)=5\) and \(d_w(x)=13\). Its complete upward reflection-neighbor list is below; all words are reduced.

| Right descents in \(J\) | Full degree 13 | Full degree 14 |
|---|---|---|
| Both \(c,d\) | `abcacd`, `bcabcd`, `cbcacd`, `bcabcacbcd` | `cacbcacd` |
| \(d\) only | `bacbad`, `abcabcad` | `bcacbd` |

The positive cover `bcacbd` loses \(c\), but \(y=\texttt{cacbcacd}\) retains both descents and has \(q_w(y)=1\). This is an actual edge: \(y=(cac)x\), where \(cac\) is the conjugate of \(a\) by \(c\). Its displayed word occurs at positions \(3,4,6,8,9,10,12,13\) of \(w\), certifying \(y\le w\).

I computed each full subword ideal with integral simple-root matrices, counted both endpoints of every single-position deletion edge **including nonreduced deletion products**, and propagated positive witnesses downward along covers before filtering neighbors. For the displayed example, applying the interval’s 90 distinct reflection labels directly reproduced the listed degrees. The assertion therefore holds for this entire block family; the computation does not settle it in general.
