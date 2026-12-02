REPORT:

**The 13-vertex hypothesis is excluded.** For \(k=3\), none of the seven \(X\to Y\) patterns admits a minimally strongly 3-connected completion without a \((3,3)\) vertex. Every final SAT refutation was checked by reverse unit propagation through the empty clause. No pattern remains timed out or unchecked.

Here `ij` denotes \(X_i\to Y_j\), with each class numbered from zero. The labelled counts fix the vertex classes before quotienting by permutations within them.

| Pattern | \((|X|,|Y|,z;t)\) | \(X\to Y\) representative | Labelled interfaces | Checked proof additions |
|---|---|---|---:|---:|
| P0 | (5,8,0;3) | `02 11 20` | 3,360 | 1,540 |
| P1 | (6,7,0;3) | `02 11 20` | 4,200 | 112,206 |
| P2 | (6,7,0;4) | `02 11 20 30` | 18,900 | 2,317 |
| P3 | (6,7,0;4) | `02 10 11 20` | 25,200 | 3,525 |
| P4 | (6,7,0;4) | `03 12 21 30` | 12,600 | 2,510 |
| P5 | (6,7,0;4) | `03 12 20 21` | 25,200 | 3,048 |
| P6 | (6,6,1;2) | `01 10` | 450 | 1,648 |

**Why this covers order 13.** For a heavy arc with witness \((L,S,R)\), charge \(|R|-1\) to its tail copy and \(|L|-1\) to its head copy, totalling 9. By fragment disjointness, each copy has capacity at most 8: the charged vertices are distinct non-neighbors in the relevant direction. A leaf has capacity at most 7. Indeed, charge 8 at a leaf tail would force \(L=\{u,w\}\); then \(w\) can send only to \(u\) and the two separator vertices, so \(w\) has outdegree 3 and indegree greater than 3. To attain outdegree 4, \(u\) must send to \(w\), giving it a second heavy arc. The head case is the reverse. Thus a heavy-tree component with \(m\ge1\) edges and \(f\) leaves satisfies \(9m\le8(m+1)-f\), so \(m\le6\). Combining this with the degree lower bound \(h\ge\max(|X|,|Y|)+4z+t\) and the required matching of size \(3-z\) leaves exactly the splits in the table, up to reversal. Independent enumeration grouped all **89,910** eligible labelled interfaces into those seven orbits.

All seven formulas were UNSAT **before any connectivity cut was added**: the necessary degree and heavy-arc witness constraints already contradicted one another. P1, the only pattern allowing two heavy-arc counts (\(h=10\) or \(11\)), accounted for 112,206 of the 126,794 checked proof additions.

Turn 4 contains the replayable CNF/proof generator and checker (`python-sat==1.9.dev17`) and all seven CNF/proof SHA-256 pairs. The temporary files did not persist across sandbox runs; the proof manifest fingerprint is `56719f6c56372bbfa624e43f30b960f5f441a4aec6b04abc6250076e5c70fb52`.

This supports the \((3,3)\)-vertex analogue **at order 13**. It supplies no counterexample and does not settle the analogue at larger orders or for general \(k\ge3\).
