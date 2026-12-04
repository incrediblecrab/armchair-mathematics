REPORT:

The weight criterion holds. Every five-partite tournament with three vertices per class and total weight below 48 is Hamiltonian. Consequently, every regular five-partite tournament with \(r=12\) contains at least **6,703,950,000 distinct three-per-class selections** with a directed Hamilton cycle. This supports Conjecture 1.2 for \((c,r,k)=(5,12,3)\); it does not settle the conjecture in general.

Only two semidegree triples were not covered by the previous certificate. Of 206 canonical Hall-witness allocations, none survived the degree bounds for either triple, so both guarantee a cycle factor. Yeo’s criterion handles the 3-strong case. Among 178 canonical allocations for cuts of size at most two, every survivor required exactly two deletions:

| \((n_2,n_3,n_4)\) | Surviving cut allocations by side sizes | Factor-exchange cases | Replayed RUP additions |
|---|---|---:|---:|
| \((0,2,3)\) | \(1\times(4,9),\ 2\times(5,8)\) | 631 UNSAT | 54,922 |
| \((0,3,1)\) | \(2\times(3,10),\ 4\times(4,9),\ 2\times(5,8)\) | 890 UNSAT | 68,161 |

Choose a factor with the fewest cycles, breaking ties by lexicographically maximizing its decreasing cycle-length tuple. Across all 16 non-Hamiltonian factor shapes and all compatible cut-role words, forbidding every improving exchange of at most four successor arcs gave a contradiction. Turn 4 replayed all **1,521** proofs through the empty clause. Aggregate certificate SHA-256: `6a7d6b0b6632de4466b4e89dfe1c51f59144732dbf1bd55bbf883585282d5d94`.

For the transfer to \(r=12\), exact enumeration of all **86** sorted profiles summing to 24 gave the unique maximum numerator \(M=7,398,680,000\) at \((6,6,6,6)\); the runner-up was \(7,258,970,000\) at \((5,6,6,7)\). With \(q=\binom{12}{3}=220\), the margin is \(48q^4-15M=1,462,680,000>0\), giving the selection bound \(q^5-\lfloor15qM/48\rfloor\) stated above. For \((c,k)=(5,3)\), the remaining gap in the research log is **\(13\le r\le28\)**.
