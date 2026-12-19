REPORT:

Every nice rank-three hexagon seed–singleton choice tested had a balanced base whose seed poset is a lattice. **No two-copy gluing in this family is a counterexample.** The enumeration covered all subsets of the distinct secants of six real projective points. It subsumes the logged 4,368 choices under that interpretation, although I did not independently reproduce the log’s count of 4,368.

| Six-point configuration | Representative secant sign patterns | Nice seed–singleton choices | Choices with a passing base |
|---|---:|---:|---:|
| No three points collinear | 37 | 729,379 | 729,379 |
| Collinear triples allowed, with at least one present | 32 | 189,959 | 189,959 |

The test used exact chamber masks. For each passing base, the same-side distance histogram equaled \(Q\), and every intersection of two principal upper sets was principal. The latter checks that **every pair has a join**, not merely that the rank counts match. At a balanced base the masks omitting the shared plane form a principal ideal, and those containing it form a principal filter. Thus pairs agreeing on the shared bit form a sublattice of the product. The diagonal glued base has polynomial \(Q^2+(tQ)^2/t=(1+t)Q^2\); no asymmetric-base search was needed.

One reproducible check uses \(s=(0,1,3,7,16,37)\) and normals \(n_{ij}=(s_i+s_j,-1,-s_is_j)\), with blocks \(\{01\},\{12,13,14\},\{02,03,04,05\}\). The base containing \((0,1,0)\) gave 40 seed regions and \(U=Q\) with coefficients \((1,2,3,4,4,3,2,1)\). Its diagonal gluing had 800 regions; all 319,600 distinct unordered pairs had a join. This settles the tested family affirmatively, not the general question for real nice arrangements.
