{
  "action": "deepen",
  "reason": "Search for a counterexample whose pairwise intersections can all be witnessed by at most seven translates. This goes beyond majority and satellite rules: it tests every intersecting signature family on those translates. The witness filter also gives a rigorous reduction in which masks need testing.",
  "hypothesis": {
    "idea": "A cluster of at most seven distinct translates supports a non-star family of density greater than 2^{-|B|}. Start at n=25, then test 27 and 29 to cover different cyclic subgroup structures.",
    "why": "Such a cluster must contain two distinct translates at distance d=|(B+t)\\B|≤3. Otherwise, applying the minimum-witness bound within the cluster gives a family/star ratio at most 2·6·2^{-4}=3/4; a singleton signature cannot beat a star either. Along the cycles of addition by t, d counts the runs of occupied positions on nonconstant cycles. Thus only masks with at most three such runs, plus arbitrary full cycles, need enumeration.",
    "compute": "Enumerate those masks up to affine symmetry. Skip masks with a verified binary-basis certificate. Anchor each remaining witness set W at a qualifying pair and enumerate its other shifts up to |W|=7. For nonempty A⊆W, compute 2^{n-|⋃_{t∈A}(B+t)|}; superset Möbius inversion gives the exact number of sets with each signature on W. Maximize the weight of pairwise-intersecting nonempty signatures. For any strict win, output n, B, W, the winning signatures, and their exact total versus 2^{n-|B|}. If none wins, distinguish exhausted cases from timeouts; the seven-witness restriction does not bound unrestricted families."
  }
}
