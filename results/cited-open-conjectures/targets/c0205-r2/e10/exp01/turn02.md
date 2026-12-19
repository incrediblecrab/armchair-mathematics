REPORT:

**All five \(F\) shapes were UNSAT.** No labeled 11-edge heavy tree on five \(X\) heads and seven \(Y\) tails admits a strongly 3-connected completion in which all eleven heavy arcs are critical. This rules out the proposed counterexample family.

Fix the matching \(x_0y_0,x_1y_1,x_2y_2\), with arcs directed from \(X\) to \(Y\). The individual screen counts trees for which at least one heavy arc had no possible separator witness, even before requiring the witnesses to share a completion.

| Extra arc in \(F\) | Tree classes reaching screen | Rejected by individual screen | Global sink cuts generated | Result |
|---|---:|---:|---:|---|
| None | 242 | 242 | 2 | UNSAT |
| \(x_3y_3\) | 228 | 60 | 12 | UNSAT |
| \(x_0y_3\) | 228 | 43 | 2 | UNSAT |
| \(x_3y_0\) | 228 | 126 | 2 | UNSAT |
| \(x_0y_1\) | 228 | 228 | 0 | UNSAT |

The search covered all **242 bipartition-preserving tree classes**. Canonicalizing the heavy tree did not fix its labeling relative to \(F\): the internal perfect matchings remained variable and paired the split copies into vertices. Each heavy arc required a cut with two deleted vertices and that arc as the sole crossing. A sink cut learned from a disconnected model applied to every tree: an empty rectangle with row and column sizes summing to ten leaves only two vertices outside its sides and violates strong 3-connectivity.

The closest case by the individual screen was \(F\) with extra arc \(x_0y_3\): **185** tree classes retained a possible witness for every heavy arc, but none admitted a single strongly 3-connected completion realizing them all. Together with the logged 10-edge exclusion, this closes the \((k,n,x,y,p)=(3,12,5,7,0)\) case up to reversal. The balanced \((6,6)\) case is not settled by this computation, nor is the general higher-\(k\) question.
