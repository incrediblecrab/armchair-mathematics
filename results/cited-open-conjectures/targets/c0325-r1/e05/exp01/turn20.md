REPORT:

**No counterexample was found.** A real all-unsafe configuration is ruled out for \((1,7,10)\). For \((1,8,9)\), **22 pairs of monochrome incidence structures remain unresolved**. None has a certified full wiring diagram or real coordinates.

**\((1,7,10)\): checkable exclusion.** The marked-point enumeration in turn 3 left 202 red structures and 15,740 blue structures. Of their **3,179,480 pairs, zero** passed the averaged Melchior inequalities. The exclusion can be replayed as follows:

1. Generate each one-color structure by adding a point to a set of pairwise disjoint existing secants, allowing the empty set. Add \(p\) by the same rule and retain its mark when identifying isomorphic structures. Every finite same-color secant needs a unique opposite-color owner. At a point on \(d\) such secants, those owners are distinct, and unsafety requires at least two *additional* opposite-color points.
2. For each surviving pair, start with 70 red-blue two-point lines. For each finite red \(k\)-point secant, replace \(k\) of those lines in the multiplicity count by one line of type \((k,1)\); do the color-reversed replacement for blue secants. Include the marked lines through \(p\). This computes the line-type counts without guessing owners.
3. For each choice of retained color sizes, sum the Melchior score over all subsets of those sizes, using \(3-m\) for a line retaining \(m\ge2\) points and zero otherwise. Use subsets containing \(p\) and both colors, or omitting \(p\) and containing at least two of each color. Every such subset has rank three, so its score must be at least three. Every pair violated at least one of these exact summed inequalities.

Thus every real nice partition of type \((1,7,10)\) has a safe colored element. Combined with the reported smaller-deletion results, this gives the inductive-factorization conclusion for that type.

**\((1,8,9)\): exclusions, not realizations.** Of 2,597 pairs passing the initial incidence bounds, 994 remained after the large-parallel-class sweeps. Exactly 597 of those admitted an all-unsafe abstract incidence cover. The first cover tested for **each of the 597** contradicted determinant-sign parity; that did **not** exclude alternate covers. After the orientation and exact-coordinate tests, turn 19 conservatively retained 29 pairs. Comparing those directly with turn 14’s completed exhaustive parity searches excludes seven more: `45, 46, 387, 394–397`. The 22 unresolved turn-13 catalog IDs are:

`32, 237–239, 243–244, 340–343, 389–392, 448–450, 454–455, 473, 544, 581`.

The evidence weighs against the all-unsafe hypothesis, but does not settle the second type. No realized candidate reached the base-region test, so there is no wrong-histogram or failed-join certificate against the proposed region-poset conclusion.
