REPORT:

**No counterexample exists for \(k=3,\ n=11,\ (a,b,c)=(5,6,0),\ q=4\).** Two separate SAT encodings returned UNSAT in all 12 inequivalent placements of the indegree-five vertex when all ten heavy arcs were required to be critical in the same digraph.

| Fixed \(A\to B\) shape | Placements tested | Proven minimum number of removable heavy arcs (lower bound) |
|---|---:|---:|
| \(4K_2\) | 2 | 1 |
| \(P_4+K_2\) | 4 | 6 |
| \(P_3+2K_2\), center in \(A\) | 3 | 4 |
| \(P_3+2K_2\), center in \(B\) | 3 | 6 |

The second encoding checked all \(55(2^9-2)=28{,}050\) ordered cuts \((X,S,Y)\) with \(|S|=2\) and nonempty sides. Every cut had to be crossed, and each critical heavy arc had to be the **sole** crossing of some cut, using the same 80 arc variables throughout. This check did not use Lemma 2.1 or the mixed-witness pruning. With criticality relaxed, every shard admitted a completion with the required degrees and heavy tree that passed all 67 vertex-deletion checks. Thus it is **joint criticality**, not connectivity or degree feasibility alone, that fails.

Together with the supplied exclusions for the other cases, this closes order 11 for \(k=3\). It does not settle the general \((k,k)\)-vertex question.
