REPORT:

No counterexample exists at \(n=2k+2\) for \(k=2,3,4\). The exhaustive search found that a strongly \(k\)-connected candidate had at most \(0,1,2\) critical heavy arcs, respectively. Minimality required all \(5,7,9\) heavy arcs to be critical.

| \(k\) | \(n\) | Candidates with fixed matching | Not strongly \(k\)-connected | Strong, 0 critical heavy arcs | Strong, 1 critical | Strong, 2 critical |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 6 | 49 | 0 | 49 | 0 | 0 |
| 3 | 8 | 12,544 | 1 | 12,228 | 315 | 0 |
| 4 | 10 | 11,082,241 | 14,065 | 10,000,992 | 734,400 | 332,784 |

**Why this rules out the entire order:** Without a \((k,k)\) vertex, the paper’s degree bounds force \(X,Y\) to partition the vertices into two sets of size \(k+1\). Strong connectivity forces a matching of size at least \(k\) from \(X\) to \(Y\): a vertex cover of size less than \(k\) would separate the surviving shores. Thus \(q\ge k\). The degree sum gives \(h-q\ge k+1\), while the heavy forest gives \(h\le 2k+1\). Equality is forced throughout, so the forward arcs are exactly the matching and the heavy arcs form a spanning tree. The enumeration totals matched the independent bipartite Prüfer counts. For \(k=4\), only simultaneous relabelings of the matched pairs were used: 2,836 omission-pair representatives and 476,077 tree completions before restoring orbit weights.

**Exact test:** After deleting \(k-1\) vertices, a nontrivial ordered cut with no crossing arc witnesses failure of strong connectivity. In a strong candidate, a cut crossed only by \(e\) witnesses that \(e\) is critical. These tests also cover smaller deletions: any failed reachability witness can be extended to \(k-1\) deletions while retaining its two endpoints. The directed cycle-power controls passed connectivity and minimality for all three \(k\) and were correctly rejected because every vertex had degrees \((k,k)\).

The smallest-order hypothesis is therefore ruled out for the tested values. A counterexample to the higher-\(k\) analogue would need at least **9 vertices for \(k=3\)** or **11 for \(k=4\)**. The computation does not settle those larger orders or contradict the cited \(k=2\) theorem.
