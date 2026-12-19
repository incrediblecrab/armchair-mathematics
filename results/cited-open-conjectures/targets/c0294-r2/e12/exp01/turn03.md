REPORT:

The local hypothesis holds. Every five-partite tournament with three vertices per class, three vertices of minimum semidegree 3, and the other twelve of minimum semidegree at least 5 has a Hamilton cycle. Together with the previous weight certificate, this proves that every regular host with \((c,r)=(5,11)\) has at least **419,821,875** distinct three-per-class selections containing a 3-balanced cycle.

**Local certificate.** No Hall obstruction survived for any of the three exceptional-class patterns \(3,\ 2+1,\ 1+1+1\), so every local tournament has a cycle factor. Yeo’s criterion handles the 3-strong case. Every remaining cut requires exactly two deletions. Up to arc reversal, only six class-table/exception allocations survived the degree bounds: two with side sizes \((3,10)\) and four with \((4,9)\), all with exceptions in distinct classes. In both cases the smaller side attains its outdegree capacity exactly. This forces the three exceptions to form a directed triangle whose vertices have precisely the two deleted vertices as their external outneighbors.

For that triangle configuration, all **16** possible non-Hamiltonian cycle-factor shapes were UNSAT when exchanges of up to four successor arcs were forbidden from improving the factor. Improvement means fewer cycles, or, at equal count, a lexicographically larger decreasing tuple of cycle lengths. The turn-2 checker regenerated the formulas and replayed **46,503 RUP additions**, including an empty clause for each shape. Thus no optimal non-Hamiltonian factor survives; no subset-DP decision was needed.

**Transfer to \(r=11\).** Of all 69 sorted profiles, \((5,5,6,6)\) uniquely maximizes the weighted numerator at \(M=2,363,700,000\); the runner-up is \(2,309,680,500\). The proved local case is the only one newly admitted by weight \(<48\). With \(q=\binom{11}{3}=165\), the strict margin is \(48q^4-15M=122,130,000\), giving the selection bound \(q^5-\lfloor15qM/48\rfloor=419,821,875\).

No counterexample to Conjecture 1.2 was found. For \((c,k)=(5,3)\), the remaining unrestricted gap is \(12\le r\le28\).
