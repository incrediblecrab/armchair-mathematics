REPORT:

No counterexample exists in the four requested tuples. Of **1,118,343** pairs \((F,H)\) up to relabeling and reversal, **2,060** passed the individual heavy-arc witness screen. None admitted a single completion realizing all the witnesses.

| \((|X|,|Y|,|F|,|H|)\) | Pair classes tested | Passed witness screen | Jointly feasible |
|---|---:|---:|---:|
| \((4,7,3,10)\) | 16,413 | 139 | 0 |
| \((5,6,3,9)\) | 88,014 | 0 | 0 |
| \((5,6,3,10)\) | 65,115 | 0 | 0 |
| \((5,6,4,10)\) | 948,801 | 1,921 | 0 |

The computation enumerated all **28,050** ordered nonempty cuts \((A,B)\) after deleting two vertices. For a heavy arc \(e\) to be critical, some cut must have \(e\) as its sole crossing from \(A\) to \(B\). For each surviving pair, the joint test used one Boolean variable per possible internal arc, enforced the degree classes, and required such a cut for every heavy arc. **All 2,060 instances were UNSAT before any additional strong-connectivity clauses were needed.** Thus individual witness partitions can survive the screen, but their requirements cannot coexist with the degrees in one digraph.

This rules out the no-high–high-vertex case at \(k=3,n=11\). Combined with the research log’s earlier exclusions, any \(k=3\) counterexample must have **at least 12 vertices**. The result supports the \((3,3)\)-vertex analogue at small orders; it neither proves that analogue in general nor challenges the quoted \(k=2\) theorem.
