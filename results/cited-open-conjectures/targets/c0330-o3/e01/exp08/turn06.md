REPORT:

**No counterexample for \(k=4\).** The exact computation rules out every complement \(F=\overline G\) that is a disjoint union of independent-bag blow-ups of paths and cycles, with arbitrary bag weights and arbitrary extra isolates. The weighted-seed hypothesis is therefore ruled out for this family; the general conjecture remains unresolved.

Since \(\overline{P_4}\cong P_4\), I computed \(h(F)\) by enumerating the at most four nonisolated retained vertices and maximizing the independent set outside their closed neighborhoods. Deleting one edge raises \(h\) by at most one. Thus saturation requires \(s=h(F)-3\) and \(h(F-e)=h(F)+1\) for **every** \(e\in E(F)\). The density test was separate: with \(m=n-s\), it requires \(|E(F)|>\binom m2-\operatorname{sat}(m,P_4)\).

| Complement \(F\) | \((n,s)\) | \(h(F)\) | \(h(F-e)\), every edge | \(|E(G)|\) | Conjectured value |
|---|---:|---:|---:|---:|---:|
| Seed \(C_{12}\) | \((12,4)\) | 7 | 8 | 54 | 42 |
| \(P_9\) with consecutive bag weights \((2,1,1,1,2,1,1,1,2)\) | \((12,5)\) | 8 | 9 | 54 | 50 |
| \(C_7\cup 2K_1\) | \((9,4)\) | 7 | 7 | 29 | 30 |

The weighted path preserves every repair jump but has four edges too many. The seven-cycle example beats the proposed value by one edge but **fails every repair**: deleting any cycle edge leaves \(P_7\), and any six of its vertices retain at least four edges, too many to embed in \(P_4\). The two isolates cannot make an eight-vertex witness.

For the \(C_{12}\) seed alone, among **22,913** weightings in \(\{1,2,3\}^{12}\) up to dihedral symmetry, **19** passed strict density and **7** were saturated; the sets were disjoint. The exhaustive independent-bag search needs no larger weights: a repaired edge lies in a clique of order \(s+2\), so its other \(s\) vertices form an independent set in \(F\) anticomplete to either endpoint bag. A bag of weight \(w\) therefore gives \(s+w\le h(F)=s+3\). Degree and vertex-cover bounds then restrict a strictly winning connected core to \(m\le13\), with at most 16 path sites or 15 cycle sites. Only **16 labelled connected weightings** survived both density and the repaired-clique bound: nine on \(C_3\), six on \(C_5\), and one on \(C_7\). All failed saturation. For disconnected cores, only two configurations reached the repair test; both failed.

The extensions also gave no winner. For a six-cycle with independent pendant bags, empty sites, and an extra disjoint matching, **none of 551,149 core weightings** passed the necessary bounds. For paths and cycles of two to five sites with linear-forest bags and an extra matching, **52** configurations passed strict density, the clique bound, and the exact \(h\) test; none passed every repair. On longer templates, restoring vertices to the bags at fixed bag independence cannot improve the density gap. The sole strictly dense starting core there was the unit \(C_7\), whose failed repair is exhibited above.
