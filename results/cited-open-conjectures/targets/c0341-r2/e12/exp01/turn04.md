REPORT:

**The hypothesis is false.** All **868,875,234** admissible edge labelings of the three non-bipyramid roots admit a **(5:2)-coloring**, so each has \(\chi_f\le 5/2\) by definition. None is a counterexample to Conjecture 1.

The edge-flip enumeration found 50 nonisomorphic nine-vertex plane triangulations, four of them 4-connected. Excluding the bipyramid \(B_7\) left the three roots below. Labelings are counted on each fixed root, without quotienting by automorphisms.

| Root degrees | Admissible labelings | Minimal separator-palette checks | Failed checks |
|---|---:|---:|---:|
| \(4^5,5^2,6^2\) | 284,715,208 | 402 | 0 |
| \(4^4,5^4,6\) | 288,723,337 | 416 | 0 |
| \(4^3,5^6\) | 295,436,689 | 363 | 0 |

The odd-girth filter was exact: each gadget contains a 7-cycle, and any shorter odd cycle must project to a simple root cycle of three, four, or five edges. The computation tested both path lengths on every such cycle, including cycles crossing the separator.

For coloring, exact walk enumeration on the ten 2-subsets of \([5]\) verified that endpoint sets \(A,B\) extend along **both** paths of label \(d\) exactly when \(d-1\le 2-|A\cap B|\le d\). Splitting each root at four vertices gave 107 ordered separator colorings up to color permutation. For every admissible labeling, the two sides shared a separator coloring: it sufficed to check the inclusion-minimal sets of colorings allowed by one side against every compatible labeling of the other. A shared coloring glues after permuting the five colors and then extends independently along every path.

Thus the whole proposed family satisfies even the stronger integral coloring bound. This supports, but does not prove, the general conjecture.
