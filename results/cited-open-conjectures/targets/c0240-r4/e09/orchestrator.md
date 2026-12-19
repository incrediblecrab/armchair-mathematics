{
  "action": "synth",
  "reason": "The projection and compression arguments together rule out a smallest counterexample at any even order. For nine-point complements, this makes n=25 the next odd composite order after the reported n=21 census.",
  "hypothesis": {
    "idea": "Prove the even-order reduction, then test every affine class of nine-point complements D in Z/25 for a family of at least 513 holes.",
    "why": "Let A_h(P) be the maximum size of a translate-agreeing family for P in Z/h. In Z/(2h), let F and U be the residues modulo h whose coordinate pairs are respectively full and nonempty in B. Project each word to its h pairwise XORs. Any two projected words agree on a translate of F. Within one projection fiber, differences are constant on each pair, so the first-coordinate labels agree on a translate of U. Thus A_{2h}(B) ≤ A_h(F)A_h(U). Since |F|+|U|=|B| and compression equates the agreement and intersection maxima, a strict violation forces a strict violation at order h.",
    "compute": "At n=25, enumerate subholes of the 25 shifts of each representative D. Group distinct holes by their exact witness mask W, weighting each mask by its hole count. A mask of size one or two cannot occur in a winner by the anchor bound. On the remaining masks, join pairs with nonempty intersection and test for a clique of weight at least 513. For a hit, output D, the maximal holes, a covering shift for each pair including diagonals, and the exact down-closure count. For a negative census, retain a checkable upper bound for every representative."
  }
}
