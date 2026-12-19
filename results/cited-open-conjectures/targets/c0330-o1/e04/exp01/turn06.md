REPORT:

**The hypothesis holds.** For \(k=6\), \(n=s+12\), and every \(s\ge4\), there is no isolate-free complement \(F\) with \(\Delta(F)\in\{9,10\}\) and \(|E(F)|\ge56\) whose host is \(K_s\vee P_6\)-saturated. Theorem 2.1 gives \(\operatorname{sat}(12,P_6)=12-\lfloor12/10\rfloor=11\), so a strict deficit requires more than \(\binom{12}{2}-11=55\) complement edges.

| \(d\) | Shape of \(F[W]\) | Rooted profiles enumerated | Passed degree and edge bounds | Passed all clique-repair constraints |
|---:|---|---:|---:|---:|
| 9 | Two-edge star plus isolates | 221 | 62 | 0 |
| 9 | Minimum vertex cover of size two | 95,932 | 1 | 0 |
| 10 | Four-edge star | 7 | 0 | 0 |
| 10 | Independent set | 45 | 45 | 0 |

**Why the search covers every \(s\).** Root at a degree-\(d\) vertex \(x\), put \(A=N_F(x)\), and let \(W\) be the remaining vertices. Repairing \(xa\) requires a common host \(s\)-clique in \(W\). Its complement in \(W\) is a \(t=11-d\) vertex cover of \(F[W]\) containing \(N_F(a)\cap W\). Each row \(a\) was allowed its **own** cover. For any one such cover, the \(s\) vertices outside it are independent and, since \(F\) has no isolates, each has a neighbor in \(A\) or the cover. Those two sets send at most \(dt\) edges each to the independent set. Thus \(s\le2dt\), without an imposed order cutoff.

For the shape reduction, write \(q=|E_F(A,W)|\), \(h=|E(F[W])|\), and \(b=|E(G[A])|\). The edge threshold gives \(b\le\binom{d+1}{2}+q+h-56\), while the maximum-degree bound gives \(q\le2b\). At \(d=9\) these imply \(q+2h\ge22\), ruling out \(h\le1\). For a star with \(h\ge3\), every two-cover contains the center, so \(q\le18-h\). A center-leaf repair needs at least \(h-1\) clique vertices in \(A\); each row touching the center also needs at least \(h-1\) host neighbors in \(A\) for its center-row repair. The resulting bounds \(\binom{h-1}{2}\le b\) and \(q+\max(0,q-9)(h-3)\le2b\) exclude every \(3\le h\le9\). At \(d=10\), a nonempty \(F[W]\) must be a star; a single edge cannot accommodate \(|W|\ge5\) without isolates in \(F\). For a larger star only its center can touch \(A\), so \(s=h\ge4\) and its center-leaf repair forces \(\binom h2\le b\le q+h-1\le9\). This leaves only \(h=4\).

**Decisive check.** Every edge of \(K_s\vee P_6\) belongs to a \(K_{s+2}\). Thus, in a target-free saturated host, adding any missing edge \(uv\) must create a \(K_{s+2}\) containing \(uv\). The direct verifier enumerated the \((s+2)\)-sets that could witness each repair and branched on the host edges they required inside \(A\), enforcing one core completion for all repairs. At \(d=9\), 16 of the 63 remaining profiles had an individually impossible repair; the other 47 had mutually incompatible repairs. At \(d=10\), all 45 had incompatible repairs. A separate SAT encoding also returned zero survivors in both degrees.

No completion reached the path-embedding test: all failed a necessary condition first. These two degrees are therefore ruled out as sources of a counterexample, not merely unpromising in a sample. This does not settle the general conjecture.
