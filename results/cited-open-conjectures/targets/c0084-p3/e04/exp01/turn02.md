REPORT:

**Two commuting omissions never hid the last detector.** Across all 46 prescribed tops in \(E_6,E_7,E_8\), there were **1,396** pairs \((x,w)\) with \(q_w(x)=0\) and positive defect somewhere in \([x,w]\). In every one, restricting to \(M_K\) removed at least one positive upward reflection neighbor, but **at least one positive Bruhat cover survived**. Exactly 678 pairs had only one surviving detector, even counting noncover edges.

| Type | Tops | Pairs \(x\le w\) in \(M_K\) | Zero-defect starts | Zero starts with a positive witness | Exactly one detector | No detector despite witness |
|---|---:|---:|---:|---:|---:|---:|
| \(E_6\) | 10 | 11,564 | 684 | 40 | 20 | 0 |
| \(E_7\) | 15 | 305,380 | 2,068 | 238 | 120 | 0 |
| \(E_8\) | 21 | 28,348,440 | 5,676 | 1,118 | 538 | 0 |
| **Total** | **46** | **28,665,384** | **8,428** | **1,396** | **678** | **0** |

The zero-start enumeration used the **full-interval** identity \(q_w(v)=2-|\{t:tv\in C_i\cup C_j\}|\): zero requires two distinct hitting reflections, one for each omitted coset. I enumerated those ordered reflection pairs, recovered the maximal representatives, and tested all 36, 63, or 120 reflections at every zero start for an actual upward endpoint in \(M_K\cap I_w\), without lifting neighbors. To test for witnesses farther above, I propagated witness flags down quotient covers among zero starts. This also accounts for witnesses outside \(M_K\), since their maximal lifts stay in the interval and preserve defect by Lemma 6.1.

The remaining **7,032** zero starts had no positive witness anywhere above them in the interval. This rules out the proposed counterexample family, not a counterexample to the general assertion.
