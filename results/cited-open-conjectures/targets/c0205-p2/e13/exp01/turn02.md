REPORT: The four-class construction yields no counterexample for \(k=3,4,5\). All 27 symmetry-reduced SAT instances were UNSAT, covering all 60 choices of reverse orbit \((a,b,\delta)\).

| \(k\) | Vertices | Shift representatives \(\delta\) | UNSAT instances |
|---:|---:|:---|---:|
| 3 | 16 | \(0,1,2\) | 9/9 |
| 4 | 20 | \(0,1\) | 6/6 |
| 5 | 24 | \(0,1,2,3\) | 12/12 |

The obstruction was the same at every order: no choice of internal shift masks met the prescribed degrees **and** admitted compatible sole-crossing cuts for all three forward-arc representatives. Each cut had \(|S|=k-1\) and was free of shift symmetry. The only constraints linking different cuts were the shared-head and shared-tail disjointness conditions of Lemma 2.1. Multiplication of indices by units and reversal with class relabeling account for the parameter reductions.

No graph reached the connectivity check; no learned connectivity constraints were needed. This rules out the hypothesis at the three tested values, but does not settle whether every minimally strongly \(k\)-connected digraph has a \((k,k)\) vertex.
