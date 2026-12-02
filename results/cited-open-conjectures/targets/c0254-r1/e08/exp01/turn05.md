REPORT:
No counterexample. All **172,467** symmetry-distinct decorated arms from non-3-edge-colorable order-18 graphs have either the L or the R guarantee. The proposed three-arm hub obstruction is ruled out for this family.

Of the 41,301 connected simple cubic graphs of order 18, exactly 1,614 lacked a perfect matching whose complement consists of even cycles. These gave 16,945 connected vertex deletions up to symmetry. Retaining the root and cap assignments gave:

| Caps | Admits O(−1) | Lacks O(−1), but admits both O(+1) and S(−1) | Neither |
|---|---:|---:|---:|
| LL | 44,660 | 0 | 0 |
| LR, both placements tested | 83,146 | 1 | 0 |
| RR | 44,658 | 2 | 0 |

The exact coloring search rejected an assignment whenever a vertex acquired a second same-color neighbor. For each valid deletion-block coloring it recorded the weight, the three terminal colors, and which terminals could accept a same-color neighbor. Combining these records with the exact cap states accounted for the attachment edges.

For a black hub with zero, one, two, or three arms using the R guarantee, the guaranteed sets of total differences \(D=|B|-|W|\) are respectively \(\{-2\}\), \(\{-2,0\}\), \(\{0,2\}\), and \(\{2,4\}\). Each contains an allowed difference while using at most one same-color hub edge. Thus even the three exceptional arm choices cannot obstruct a 2-quasi-bisection, including in triples with repetition. This supports the conjecture for the tested construction, not for cubic graphs in general.
