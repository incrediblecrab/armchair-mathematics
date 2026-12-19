REPORT:

**The local hypothesis is true.** Every regular five-partite tournament with four vertices per class contains a 2-balanced cycle. In fact, at least **696 of its 7,776** two-per-class subsets contain one. This rules out a counterexample at \((c,r,k)=(5,4,2)\); it does not settle Conjecture 1.2 in general.

**Local certificate.** Label the five pairs \(\{0,1\},\{2,3\},\ldots,\{8,9\}\). With no exceptional vertex, the semidegree spread is at most \(5-3=2\), below Proposition 2.5’s threshold of 3. Otherwise, relabel the exception as vertex 0 and reverse all arcs if necessary. Its outneighborhood then has one of the three forms below. Each SAT instance fixed its eight incident arcs, constrained every other outdegree to \([3,5]\), and forbade every compatible directed Hamilton cycle.

| Outneighbors of 0 | Hamilton-cycle clauses | Result | Verified proof additions |
|---|---:|---|---:|
| \(\{2\}\) | 14,064 | UNSAT | 13,432 |
| \(\{2,3\}\) | 24,192 | UNSAT | 11,225 |
| \(\{2,4\}\) | 24,096 | UNSAT | 9,128 |

Each proof was independently checked by reverse unit propagation and derived the empty clause. The verification run wrote the CNFs and proofs to `fivepartite-verified-_4l965nf/` under the names `one`, `same`, and `distinct`.

**Expectation certificate.** Conditional on selecting a vertex, the four hypergeometric convolutions gave expected-score numerators \(0,0,72,108,108,162,198,236\), all over \(6^4=1296\), for sorted profiles `0044, 0134, 0224, 0233, 1124, 1133, 1223, 2222`, respectively. The unique worst profile is the evenly spread `2222`. Each of the 20 vertices is selected with probability \(1/2\), so the expected total score \(S\) is at most \(10(236/1296)=295/162\).

A subset with \(S\le1\) has no source or sink and at most one vertex of minimum semidegree below 3, so the verified local hypothesis applies. Since \(\Pr(S\ge2)\le295/324\), at least \(6^5(1-295/324)=696\) subsets contain a Hamilton cycle. Each such cycle is 2-balanced in the original tournament, and distinct subsets give distinct cycles.
