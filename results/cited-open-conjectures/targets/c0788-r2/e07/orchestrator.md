{
  "action": "deepen",
  "reason": "Target unrestricted n=14. The 24 direction scores sum to 336N, so every counterexample has a nonpositive score in some direction. Pair cancellation gives a cheap, rigorous way to prune whole branches of the profile search before assigning horizontal coordinates.",
  "hypothesis": {
    "idea": "Search the 29-point height profiles modulo 7 first, splitting each height by parity only when its branch can still yield a nonpositive score.",
    "why": "Let T=binom(29,14), and let P_d count 14-subsets with height sum zero modulo d. Among subsets counted by P_7, let Q count even height sums minus odd ones. Then 2P_14=P_7+Q, so the direction score is S=T+4P_7−3P_2+12Q. With m disjoint opposite-parity pairs at equal heights modulo 7, swapping the first singly occupied pair cancels its contribution to Q. Hence |Q|≤B_m=[z^14](1+z²)^m(1+z)^(29−2m), even if further pairs have not yet been assigned.",
    "compute": "Enumerate seven-bin profiles up to affine symmetry and compute P_7 once per profile. Branch on even/odd splits, capping each resulting bin at 14. Prune when T+4P_7−3 max(P_2)−12B_m>0, maximizing P_2 over feasible total odd counts; retain equality. Compute S exactly at surviving leaves. For S≤0, enumerate horizontal residues modulo 7 within each exact height, with multiplicity at most two. Over F₂ require opposite horizontal parity bits for doubles and bit sum 1 for every 14-subset cancelling in height modulo 14 and horizontally modulo 7. A solution reconstructs 29 distinct points by CRT. Report a counterexample only with those coordinates and an independent exact count N=0 by cardinality-and-coordinate DP."
  }
}
