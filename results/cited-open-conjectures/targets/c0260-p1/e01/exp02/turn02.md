REPORT:
**No counterexample exists in this family.** All 33 nonempty substitution orbits admit a \((1^{2},2^{4})\)-packing edge-coloring, covering all \(2^{10}-1=1{,}023\) labeled placements. The verified orbit counts for \(|S|=1,\ldots,10\) were \(1,2,4,6,6,6,4,2,1,1\). Each coloring came from the unrestricted CNF and was checked independently: every color class was a matching, and the endpoints of each strong class induced exactly its assigned edges.

The proposed obstruction **does occur locally**, but it does not prevent a coloring. With all ten vertices replaced, the blocks at \(\{1,2\}\) and \(\{3,4\}\) use strong palettes \(\{3,4\}\) and \(\{2,5\}\). Their joining edge has no available strong color, but it takes ordinary color \(1\). It is the only one of the 15 joining edges whose two blocks exhaust all four strong colors in this witness.

The exact certificate for that 50-vertex graph is:
```text
150055555444544/014301/102410/021410/301210/301210/301210/301210/501210/301210/301210
```
Digits \(0,1\) are ordinary; \(2,3,4,5\) are strong. Order the Petersen vertices lexicographically as two-element subsets. The first field colors the 15 joining edges in lexicographic endpoint order. Each subsequent field colors one block in vertex order: the first three digits give the edges from one hub to its ports in lexicographic order of the former neighbors, and the last three do the same for the other hub.

This rules out the Petersen substitution hypothesis, not counterexamples to the general conjecture.
