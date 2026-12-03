REPORT:

No counterexample: at \(r=k=4\), every sequence in the four-pair-plus-one-mark family of length \(8q-4\) has a \(4q\)-term zero sum. If no unmarked selection works, **exactly \(D=q/p\) copies of the mark suffice**, regardless of its projection or height. This excludes the family, not a counterexample to Conjecture 1.1 elsewhere.

The exact computation checked all obstructed cap profiles through their interval signatures at \(q=16,25,27,32,49,64,81,121,125\). All **169,656** normalized height checks passed. In **66,028** of them, no individual nonroot pair covered its own height subgroup; the repair genuinely needed the sum of two images.

**Why the exclusion holds for every prime power.** Order the pair heights by additive order \(H_0\ge H_1\ge H_2\ge H_3\) and put \(d=H_0/H_1\). By the unmarked interval criterion, failure forces \(5\le d\le D\), \(m\ge q-d+4\ge D\), and \(\sum_{i>0}\Delta_i\le d-5\). For the mark’s barycentric coordinates \(b_i\), take the least residues \(\rho_i=(-Db_i)\bmod q\). Add \(q\) to exactly \(4-(D+\sum_i\rho_i)/q\) distinct nonroot residues. This number is between one and three. The resulting pair totals \(n_i\), together with \(D\) marks, have length \(4q\) and projection zero.

In pair zero, the upper count \(\min(n_0,D\lfloor B_0/D\rfloor)\) fits both caps since \(A_0+B_0\ge q+3\) and \(n_0\le q-D\). Its height and the mark contribution lie in the subgroup \(P\) of order \(p\). At least two nonroot totals are positive: they sum to at least \(3q\), and each is at most \(2q-D\). For each positive total, the feasible upper-count interval has size
\[
|J_i|\ge D-1-\Delta_i\ge D-d+4\ge H_i/p.
\]
It therefore contains a multiple of \(H_i/p\), allowing a contribution in \(P\). If one interval has size at least \(H_i\), that pair can cancel all the other contributions in \(P\). Otherwise the height images are injective on their intervals, and any two active images have sizes summing to at least \(2D-d+3>H_1\). Their sum covers the entire subgroup of order \(H_1\), including the required target. Either case gives a feasible multiplicity profile with positive indexed weight.

**Rebuildable exact check.** At \(q=25\), use projections \(0,e_1,e_2,e_3\), lower heights zero, upper heights \((1,5,10,15)\), and respective cap pairs \((24,4),(24,24),(24,24),(24,24)\). Add 24 copies of the mark \(((1,1,0),7)\). There are **zero** unmarked 100-term zero sums. Taking five marks and pair counts \((5,0),(24,21),(24,21),(0,0)\) gives ordinary coordinate sum \((50,50,0,350)\); this profile alone contributes **7,400,833,301,385,216** indexed subsequences. Summing the binomial weights over all feasible profiles gives the full coefficient \(N_{100}=\texttt{1310734572901741952716543745728999405160215132416}\).
