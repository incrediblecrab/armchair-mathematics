REPORT:
**Neither twin-class family contains a counterexample.** With the prescribed filter forbidding heavy arcs between two nonsingleton classes, the exact minimum is **six removable heavy quotient arcs** for both \(k=4\) and \(k=5\). Even without that filter, the exact minimum is **three** in each family.

These quotients attain the filtered minima. Classes are numbered \(0,\ldots,7\) in the stated weight order; bit \(j\) of row \(i\) denotes \(i\to j\). The last two columns count individual arcs in the expansion, not quotient arcs.

| \(k\) | Quotient row masks | Vertex-deletion sets checked | Critical arcs | Removable arcs |
|---|---|---:|---:|---:|
| 4 | `30,37,88,49,74,196,160,31` | 299 | 40 | 17 |
| 5 | `134,160,74,144,46,131,61,92` | 1,471 | 60 | 21 |

Both expansions remained strongly connected after every deletion of at most \(k-1\) vertices, and neither had a \((k,k)\) vertex. At \(k=4\), the removable quotient arcs were \(5\to2\) and \(7\to\{0,1,2,3,4\}\). At \(k=5\), they were exactly \(\{6,7\}\to\{2,3,4\}\). The latter quotient also had one **critical** heavy arc, \(0\to2\): delete that arc and all four vertices of class 7. Then classes \(\{0,1,5\}\) have no arc to the surviving classes \(\{2,3,4,6\}\).

For the lower bounds, an independent encoding enumerated all expanded cut profiles \((X,S,Y)\) with nonempty sides and \(|S|=k-1\), allowing twins to lie on different sides: 17,332 profiles at \(k=4\) and 40,386 at \(k=5\). An individual arc has a deletion witness exactly when it is the sole \(X\to Y\) arc of such a cut. Using this test, a bound of five removable quotient arcs was UNSAT with the filter; without it, two was UNSAT and three was attained. This rules out the two specified families, not the general \(k\ge3\) conjecture.
