[
  {
    "idea": "Search six translates whose three-witness families beat a single filter. Start with n = 16, 18 and |B| = 6, 7.",
    "why": "Six witnesses allow a choice that two-filter exchange misses: two triples of witness labels conflict only when they are complements. In the noncyclic model where the six witnesses are the edges of K4, choosing the four triangle profiles gives density 5/16, beating the one-edge density 1/4. The test is whether cyclic translates can produce favorable profile counts without realizing K4 exactly.",
    "compute": "Enumerate B up to affine equivalence and six-shift sets T up to translation, requiring six distinct translates. Let w(J) count sets containing exactly the witnesses labeled by J within T. Compute all 64 weights by Möbius inversion from 2^(n−|⋃_{t∈J}(B+t)|). Take every profile of size at least four and the heavier triple from each of the ten complementary pairs. The resulting size M is exact: every two chosen profiles share a label.",
    "progress_signal": "M > 2^(n−|B|) certifies a win. Save B, T, the ten triple choices and the integer weights; a shared label gives a witnessing shift for every pair. If no M crosses the threshold, that rules out this six-witness rule for the tested parameters."
  },
  {
    "idea": "Test quadratic-residue complements D modulo 19 and 23 for a family invariant under multiplication by 4 and 2, respectively.",
    "why": "Unlike the seven-point example, every two-point hole has four covering translates at 19 and five at 23. Thus adding a pair does not force a principal family. Multiplication preserves D and lets the search test whole orbits of larger holes without requiring the family to be translation-invariant.",
    "compute": "For each prime p, take D to be the nonzero squares and B its complement. Enumerate submasks of (D+s) ∩ (D+t) for s ≠ t; these include every hole eligible for a strict win. There are at most 2,736 and 8,096 submasks before deduplication, respectively. Store W(X) = {t : X ⊆ D+t}. Discard multiplier orbits containing two holes with disjoint W masks. Join two remaining orbits if every cross-pair has intersecting masks, then find a maximum clique weighted by orbit size.",
    "progress_signal": "The strict targets are 513 holes at 19 and 2,049 at 23. Expand a winning clique and save one shift from W(X) ∩ W(Y) for each pair of maximal holes, including self-pairs. A smaller optimum excludes only the specified symmetry."
  },
  {
    "idea": "Look for a nonlinear binary agreement code built from cosets of a two-dimensional toggle space, then convert it to an intersecting family. Use n = 11 and |B| = 4, 5.",
    "why": "Two words can agree on a translate using both zeros and ones. This permits an XOR-symmetric search unavailable for intersections directly. Coordinate up-compression preserves agreement on some translate and preserves size. In the resulting upset, flipping all jointly absent bits in one member leaves its agreement with the other exactly their original intersection.",
    "compute": "Enumerate B up to affine equivalence and H = span(u,v) for independent masks of weight two or three. Call z good if it vanishes on some B+t. Keep H only if all its words are good but no one translate is untouched by both generators. Among the 512 quotient cosets, mark a coset good only if all four words are good. Search for a clique containing the zero coset, joining cosets when their XOR is good; only good cosets can join zero. For a bounded first run, take the 24 inequivalent instances with the most good cosets.",
    "progress_signal": "A clique of 33 cosets for |B| = 4 or 17 for |B| = 5 gives 132 > 128 or 68 > 64 words. Expand and up-compress that list, then independently verify its size and record a shift in the intersection of every pair of minimal members. The coset count alone is not the final certificate."
  }
]
