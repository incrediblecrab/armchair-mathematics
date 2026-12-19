REPORT: The balanced \(C_5\) blow-up misses by exactly one vertex for every \(t=3,\ldots,7\). The minimum, over **all** balanced words, of the longest blue ordered alternating path is \(2t+1\), not the required \(2t\). No counterexample to Conjecture 4.22 was found.

| \(t\) | Balanced words covered | Word attaining the minimum | Longest blue AP | Copies of that length |
|---:|---:|---|---:|---:|
| 3 | 168,168,000 | `131303104042242` | 7 | 13 |
| 4 | 305,540,235,000 | `30133010110324422424` | 9 | 24 |
| 5 | 623,360,743,125,120 | `4402242422141113301330003` | 11 | 134 |
| 6 | 1,370,874,167,589,326,400 | `023303030300134421112212214444` | 13 | 122 |
| 7 | 3,177,459,078,523,411,968,000 | `11311414344343313414302022020020220` | 15 | 182 |

For the **lower bound** on each minimum, the search assigned residues from both ends of the word, using only rotations and reflections of the residue labels as symmetries. It pruned a branch only when every completion forced a blue path: either on a two-class clique plus one outside vertex, or in a projection retaining the assigned ends and all unassigned members of one two-class clique. The projection used only edges guaranteed blue regardless of the unresolved labels. For each \(t\), the pruned branches accounted for exactly \((5t)!/(t!)^5\) labelled words.

For the **attaining words**, positions are vertices and a pair is red precisely when its digits differ by \(\pm1\bmod 5\). An independent interval computation verified each maximum and copy count: start with a blue edge \(i<j\); after an edge \((i,j)\), try every blue neighbour of \(j\) strictly between \(i\) and \(j\). This generates exactly the paper’s smallest, largest, next-smallest, next-largest path order.

The hypothesis is ruled out through \(t=7\). The exact one-vertex gap persisted throughout, but the computation does not rule out \(t\ge8\) or settle the conjecture for unrestricted colourings.
