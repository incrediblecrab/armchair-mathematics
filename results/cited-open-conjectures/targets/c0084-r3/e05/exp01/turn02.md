REPORT:
**No counterexample among the 16 proposed tops.** Of 4,948 maximal bottom–top pairs, 2,579 had zero defect at \(x\). Exactly 99 of those had a positive witness above \(x\), and all 99 had a positive literal upward reflection neighbor in \(M_J\). Both \(B_3\) controls recovered \(\ell(iw_0)=8\), \(d_{iw_0}(ab)=8\), and \(d_{iw_0}(iab)=9\).

All 99 cases requiring detection had \(h=e\): respectively 13, 24, 34, and 28 for \(v=e,c,ac,bc\). The table counts positive upward images **before** any maximal lift:

| Loses neither descent | Loses only \(a\) | Loses only \(b\) | Loses both | Bottom–top pairs |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 6 |
| 2 | 2 | 0 | 0 | 4 |
| 2 | 2 | 2 | 2 | 1 |
| 4 | 0 | 0 | 0 | 88 |

**Closest case:** Put \(P=bacbac\), \(w=P\,badbadba\), and \(x=P\,ba\). Here \(d_w(x)=\ell(w)=14\). The three upward images \(P\,adb,\ P\,bda,\ P\,bad\) all have degree 15 but lose \(a\), \(b\), and both descents, respectively. The **complete** list of literal maximal upward neighbors is \(P\,dba\) (degree 15) and \(P\,dadba\) (degree 14). Thus the conjugate reflection \(P d P^{-1}\) supplies the sole detector.

The computation built each full ideal by subwords, counted all reflection edges by reversing single-letter deletions of reduced words, and propagated positive witnesses down covers independently. The proposed gluing does block positive images in all three ways, but never blocks every detector in this family; the general statement remains undecided.
