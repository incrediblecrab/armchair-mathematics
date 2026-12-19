REPORT:
**No counterexample exists in the four specified cases.** On the 13-vertex distance-four host, all four SAT instances were UNSAT, with the proofs independently checked by reverse unit propagation (RUP). None produced a model requiring a connectivity cut.

| Role order | \(P\to Q\) arcs | Degrees and light count alone | With heavy-arc witnesses |
|---|---:|---|---|
| `PQPQPQ-R-PQPQPQ` | 2 | Feasible | UNSAT, 30 RUP steps |
| `PQPQPQ-R-PQPQPQ` | 3 | Feasible | UNSAT, 46 RUP steps |
| `PPQQPQ-R-QPPQPQ` | 2 | Infeasible | UNSAT, 45 RUP steps |
| `PPQQPQ-R-QPPQPQ` | 3 | Infeasible | UNSAT, 57 RUP steps |

The two layouts fail for different reasons. In the **alternating layout**, the degrees force heavy arcs \(1\to0,\ 3\to0,\ 12\to9,\ 12\to11\). For neither light count can one arc assignment give *every* selected heavy arc a two-vertex separator on which it is the sole crossing from \(X\) to \(Y\). The search imposed no interval restriction on \(X\) or \(Y\).

In the **second layout**, there is a direct counting certificate: vertices 0 and 1 each need three outgoing arcs but have only two eligible non-\(Q\) heads each. That forces at least two light arcs. Vertex 12 needs three incoming arcs, and only vertex 10 among its eligible tails \(8,9,10,11\) is not \(P\). That forces two **additional** light arcs into 12, so the total is at least four.

These two proposed layouts are ruled out. The result does not exclude other layouts on this host or settle the simultaneous-degree question for \(k=3\).
