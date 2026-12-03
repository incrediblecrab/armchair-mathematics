REPORT:
**The exact search gives \(R_{\mathrm{ord}}(\mathrm{MC}_3,\mathrm{AP}_{11})=25\), as conjectured.** No 25-vertex colouring survives, and an explicit 24-vertex colouring avoids both graphs. This rules out \((3,11)\) as a counterexample, not a counterexample at other parameters.

**Lower-bound certificate.** Place the following types in vertex order:
```
0 2 0 2 0 2 0 2 0 2 4 4 4 4 1 4 3 1 3 1 3 1 3 1
```
Colour a pair red exactly when its types differ by \(1\) or \(-1\) modulo 5. This gives 115 red edges. Direct enumeration found **0 red triangles among 2,024 triples** and **0 blue \(\mathrm{AP}_{11}\) among 2,496,144 increasing eleven-tuples**, testing traversal ranks \(1,11,2,10,3,9,4,8,5,7,6\).

**Upper-bound exhaustion.** Saturating red preserves avoidance. Using the pentagon reduction in the research log, choose a pentagon of maximum total red degree among those avoiding the four highest-deficit vertices. An ordinary vertex of type \(i\) cannot have higher degree than anchor \(i\): otherwise it could replace that anchor. With this restriction, the census gave:

| Exceptions \(q\) | Candidate anchor-deficit and attachment profiles, up to pentagon symmetry | Distinct maximal red graphs passing all filters |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 6 | 12 |
| 2 | 27 | 0 |
| 3 | 5 | 0 |
| 4–5 | 0 | 0 |

For the balanced graph, no class-word prefix survived to length 15. For the twelve one-exception graphs, deleting the exception and restoring the ordinary red pentagon joins can only remove blue edges. The three resulting ordinary size profiles admitted **4,752**, **32,232**, and **29,892** avoiding words, respectively. Reinserting the exception and assigning its red neighbours covered all twelve graphs. After pruning only branches with a forced blue path, **3,789,855 fully specified lifts were tested; every one contained a blue \(\mathrm{AP}_{11}\).**
