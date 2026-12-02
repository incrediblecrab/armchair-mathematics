REPORT:

**No counterexample exists in this family.** For a black hub, \(D=-2\) is attainable for every triple of arm lengths, even if the mask and tile variant change at every step. For three empty arms the full support is exactly \(\{-2\}\). This rules out the hypothesis, not a counterexample to Conjecture 1.2 elsewhere.

The decisive local certificate is that **every mask admits a tile coloring with both ports white and tile sum \(-2\)**, including its attached midpoint caps but excluding the terminal cap. The 16,384 masks of Petersen minus one edge yielded 1,340 distinct boundary tables; the 32 outer-midpoint-port masks yielded 10 more.

To reproduce the certificate, label the outer cycle \(0,\ldots,4\), the inner star \(5,\ldots,9\) with step two, and the spokes \((i,5+i)\). A hex integer specifies the black vertices by their set bits; unlisted vertices are white before extending over capped midpoints.

| Tile | Black sets, in order | Masks newly covered, in order |
|---|---|---|
| Delete \((4,0)\); mask any subset of the 14 remaining edges | `22a ca e8 18a 324 382 aa 28a 2a2 328` | 11307, 2688, 1340, 531, 275, 188, 29, 10, 11, 5 |
| Same tile, spoke masks only | `22a` | 32 |
| Use midpoints of outer edges \((0,1),(2,3)\) as ports 10, 11; cap the other outer midpoints and mask any spokes | `d9` | 32 |

Coverage was checked with one same-color-neighbor slot per vertex, exactly the condition that monochromatic components have order at most two. Direct cap enumeration gave exactly two valid cap colorings for each bridge-neighbor sign \(s\); both have port sign and cap sum \(-s\). Thus a capped midpoint contributes zero together with its cap. An ordinary equal-color edge occupies both endpoint slots. A masked edge with equal ends occupies neither; for unequal ends, the check assigns the edge to one free endpoint, with no endpoint assigned twice.

**Why this settles all lengths:** An empty arm at a black parent contributes \(-1\) across a bichromatic bridge. Inductively, prepend a certified white-port tile. Its sum is \(-2\), and at its white exit the remaining arm contributes \(+1\) by color reversal. The extended arm therefore still contributes \(-1\) across a bichromatic bridge. Three such arms give \(D=1-1-1-1=-2\), with no length bound or truncation of intermediate sums.
