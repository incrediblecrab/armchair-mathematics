REPORT:

**None of the five three-light profiles gives a counterexample.** Among 1,191 heavy forests passing the component-size sieve, zero admitted two degree-feasible halves whose marks covered every heavy arc. No port bijection reached the 121 deletion tests.

| \((p,q,\ell,h)\) | All forest classes | Passed size sieve | Some arc lacked a candidate mark | Marks jointly infeasible | Covering pairs |
|---|---:|---:|---:|---:|---:|
| \((6,9,3,13)\) | 3,489 | 25 | 25 | 0 | 0 |
| \((6,9,3,12)\) | 2,962 | 227 | 199 | 28 | 0 |
| \((7,8,3,13)\) | 5,388 | 52 | 52 | 0 | 0 |
| \((7,8,3,12)\) | 4,385 | 354 | 350 | 4 | 0 |
| \((7,8,3,11)\) | 2,760 | 533 | 516 | 17 | 0 |

Forest coverage was checked against an independent labeled count for each profile. For the 49 forests that survived the individual-mark test, two exact computations agreed: SAT found no cover, and an independent search using Hall’s inequalities ruled out even the relaxation allowing a marked shore to have **at most** three external neighbors.

The obstruction also has a short structural explanation. Write \(Q\) for a witness with \(X\subseteq Q\), and \(P\) for one with \(Y\subseteq P\). A pure shore needs at least three vertices: with at most two, the degree-four requirement cannot be met across a two-vertex separator with only one crossing arc. At a shared head, the \(X\)-shores are disjoint, but a \(P\)-witness puts all but at most two vertices of \(Q\) in \(X\). Thus only two \(Q\)-witnesses can meet at a head; dually, only two \(P\)-witnesses can meet at a tail. Every nontrivial heavy component must therefore be a star, with at most \(\max(\lfloor q/3\rfloor,\lfloor p/3\rfloor)\) edges by shore disjointness. In all five profiles, the \(15-h\) components cannot hold \(h\) edges.

This closes the five specified profiles, not the general \(k\ge3\) question.
