REPORT:
The balanced \((\ell,h)=(3,9)\) hypothesis holds at \(k=3,n=12\): **every strongly 3-connected completion in this family has at least one removable heavy arc.** No counterexample was found.

With \(F\) fixed as a three-edge matching, the search exhausted all **384** bipartition-preserving heavy-forest classes, accounting for **50,388,480** labeled forests. The exclusions were:

| Reason for exclusion | Classes |
|---|---:|
| A heavy degree of at least five leaves no room for an internal perfect matching | 43 |
| At least one heavy arc has no possible witness rectangle under the local margin and matching constraints | 186 |
| The local screen passes for every arc, but the nine witness constraints on shared \(P,Q\) are jointly UNSAT | 155 |

No class timed out or remained unsearched. **No strength cut was needed:** criticality in a strong completion requires a rectangle with row and column counts summing to \(12-2=10\) whose sole entry equal to one is the given heavy arc. The nine required rectangles were already incompatible before enforcing strong connectivity.

This rules out the unrestricted balanced \((3,9)\) family, not the other balanced parameter pairs or the higher-\(k\) analogue in general.
