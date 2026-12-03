REPORT:

**No counterexample exists at \((k,n-s)=(6,11)\) with reduced complement maximum degree 8 or 9**, for any \(s\ge4\). Since \(\operatorname{sat}(11,P_6)=10\), a counterexample needs at least \(\binom{11}{2}-10+1=46\) complement edges.

| \(\Delta(F)\) | Rooted fringe profiles | Passed clique screen | Completions tested | Already contained target | Target-free, failed a repair | Saturated survivors |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 24,253 | 159 | 336 | 89 | 247 | 0 |
| 9 | 72 | 51 | 61 | 0 | 61 | 0 |

The enumeration allowed each neighbor of the root its **own** admissible cover, of size two for degree 8 and one for degree 9. No cutoff on \(s\) was imposed; only orders \(15\) through \(19\) survived the clique screen. For each tested completion, the exact target test deleted five outsiders, required at most six remaining nonisolates in \(F\), and checked whether those vertices, padded with isolates to six, embedded in \(\overline{P_6}\). The same test on \(F-e\) checked repairs. Exact SAT constraints excluded other completions sharing an original target or lacking a required repair; every surviving profile was exhausted. The table counts profiles and tested completions, not graph isomorphism classes.

These two degrees are ruled out. **Degree 7 remains unresolved at this order:** \(D\le5\Delta(F)+11\) permits \(D=46\) at equality. Thus the computation supports the conjecture in the tested cases but does not settle the entire order or the general statement.
