{
  "action": "deepen",
  "reason": "At (13,2,3), two product splits give 650 and 638, but the orbit search tested only trades with at most three donor orbits. At (14,2,3), the extra coordinate doubles the benchmark to 1300. Both cases admit an exact unrestricted search with only one forbidden partner per set and partner rank.",
  "hypothesis": {
    "idea": "A simultaneous trade across several ranks may beat 650 on 13 points or 1300 on 14 points, without respecting the tested orbit symmetry.",
    "why": "Ordinary left shifts preserve both intersection and union bounds, so an optimum may be taken shifted. For a fixed A and partner rank l, put h=max(p,|A|+l-n+q). A rank-l partner is bad exactly when it meets A in fewer than h points. Let C be the l smallest elements of the complement of A together with the first h-1 elements of A, taking the union before selecting the l smallest. Then C is bad and lies componentwise to the left of every bad partner: in every prefix, a bad partner uses at most h-1 points of A. Thus a shifted family containing A has a bad rank-l partner if and only if it contains C.",
    "compute": "For n=13,14 and (p,q)=(2,3), use Boolean membership variables on ranks p through n-q. Impose adjacent left-shift implications and x_A+x_C<=1 for every A and partner rank l. Test feasibility at counts 651 and 1301 respectively, using lower bounds rather than equalities. For a witness, export the family and verify its count, minimum pair intersection, maximum pair union, and the Katona benchmark over every split. For an exclusion, retain a checkable infeasibility certificate; a timeout is inconclusive."
  }
}
