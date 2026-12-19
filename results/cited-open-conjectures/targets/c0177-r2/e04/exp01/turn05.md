REPORT:

Every ring of two or more lobes from the specified nine bases is \((1,1,2,3)\)-packing colourable, for every choice of deleted edge, orientation, order, and repetition. **Closing the last seam cannot produce a counterexample in this family.** This does not settle the general subcubic question.

I tested all 708 oriented edge deletions: 30 from Petersen, 48 from the 16-vertex rim, and 630 from the seven pentagon examples. Exact SAT enumeration on each cut lobe gave 24 distinct relations between its two port profiles. Composing with seam compatibility reduced these to 22 transfer relations. The test is exact: a shortest path using two seams has length at least \(1+2+1=4\), so every forbidden same-colour pair is internal to a lobe or detectable across one seam.

The decisive result is a **common closing profile**. In colour order \((0,1,A,B)\), every length-two product and every length-three product contains the diagonal entry \(p\to p\) for \(p=(0,1,1,2)\). There were 45 distinct products at length two and 39 at length three. Since every length \(k\ge2\) is a sum of twos and threes, the blocks concatenate at that same profile for arbitrary ring length. Full product closure gave 49 distinct products at lengths at least two; each had at least eight diagonal entries.

As a direct check, take three Petersen copies with outer cycle \(0,\ldots,4\), spokes \(i\sim 5+i\), and inner edges of step two modulo five. Delete \(0\!-\!1\) in each and join vertex 1 of each copy to vertex 0 of the next, cyclically. In vertex order \(0,\ldots,9\) per copy, `0210210031 0010111230 2120100113` has minimum same-colour distances **\((2,2,3,5)\)** in the intact ring.
