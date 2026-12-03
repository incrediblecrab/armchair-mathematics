REPORT:
**All 35 ordered block-size vectors were certified UNSAT.** No colouring on 27 vertices partitioned into five consecutive blue cliques avoids both a red ordered \(\mathrm{MC}_5\) and a blue ordered \(\mathrm{AP}_7\). The proposed construction is ruled out; this does not establish the conjectured Ramsey number of 27.

| Deficit partition | Ordered vectors refuted | Red transversal-cycle clauses per vector |
|---|---:|---:|
| \(3\) | 5/5 | 3,888 |
| \(2+1\) | 20/20 | 4,320 |
| \(1+1+1\) | 10/10 | 4,500 |

Every edge on the five interfaces was independently free. For each sorted 7-set \(a<b<c<d<e<f<g\), the encoding required at least one red edge among \(ag,bg,bf,cf,ce,de\), exactly the paper’s prescribed zigzag. Each UNSAT proof was independently checked by reverse unit propagation against the cycle clauses and all distinct unblocked path clauses, before subsumption. The 20 vectors with \(|B_5|=6\) took at most 51 checked proof additions each; the 15 previously unresolved vectors took 716–11,779 each.

Fixing the non-interface edges red loses no candidate: every red monotone 5-cycle must use one vertex from each block, so it uses only interface edges. Recolouring any other inter-block edge red can therefore destroy blue paths without creating a red cycle. Thus the exclusion holds even for arbitrary inter-block colours, but says nothing about colourings without such a five-block partition.
