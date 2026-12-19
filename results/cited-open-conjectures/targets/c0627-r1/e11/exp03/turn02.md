REPORT:
**No counterexample: the entire proposed family has a \(4q\)-term zero sum.** The same profile works for every \(q=3^n\), \(n\ge2\), and every \(0\le D\le q-5\), because it uses neither the weak upper origin nor the lower mark.

In lower order \((0,e_1,e_2,e_3,u)\) and upper order \((0,Ue_1,Ue_2,Ue_3)\), select multiplicities
\[
(q-2,\,3,\,2,\,q-3,\,0)\ ;\ (0,\,q-1,\,q-2,\,3).
\]
Each layer contributes \(2q\) terms, and every used multiplicity is at most \(q-1\). The four integer coordinate sums are \((2q,2q,q,2q)\): in particular, the three copies of \(Ue_3\) contribute \(3(q/3)=q\) to the second coordinate. Thus this profile alone contributes exactly
\[
\left[(q-1)\binom{q-1}{2}\binom{q-1}{3}\right]^2>0
\]
indexed subsequences to \(N_{4q}\).

At \(D=q-5\), exhaustive enumeration of the full sequence gave \(N_q=0\) in all three runs. The exact \(4q\)-term results were:

| \(q\) | Feasible profiles by upper length \(0,q,2q,3q\) | Full indexed count \(N_{4q}\) |
|---:|:---|---:|
| 9 | \(0,451,1113,8\) | `1537854622726944` |
| 27 | \(0,18353,26467,9\) | `59481997496705486075395979466201819152870789834768931` |
| 81 | \(0,567179,648742,9\) | `115079002389249079243030827377998376886693579926970873202389184416856594378623274053147971866718835319482572501794970927480102906191111292668702490309735376326866886400` |

Even with no marks and exactly \(2q\) terms from each layer, the feasible profile counts grew from \(128\) to \(1{,}568\) to \(15{,}617\). The negative overlap margin therefore does not signal avoidance here. The uniform witness rules out this family, not a counterexample elsewhere.
