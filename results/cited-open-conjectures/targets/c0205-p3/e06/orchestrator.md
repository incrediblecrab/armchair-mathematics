{
  "action": "deepen",
  "reason": "At n=13, a counterexample’s augmented adjacency matrix can differ from an inclusion-minimal core by at most one entry for k=3 and by none for k=4,5. This gives an unrestricted search that postpones vertex pairing until the final perfect-matching test.",
  "hypothesis": {
    "idea": "Search for a 13×13 binary matrix H that meets every nonempty rectangle with row and column counts summing to 14−k, and is inclusion-minimal with that property. Test G=H and, only for k=3, every G obtained by adding one missing entry.",
    "why": "The heavy forest gives h≤n+p−1. Combining this with h=m−kn+kp+q and 2(m−kn)≥n+p gives (2k−1)p+2q≤11. Thus p<k; deleting the p doubly slack vertices leaves a strongly (k−p)-connected digraph, so the cut from the tight-out bank to the tight-in bank has q≥k−p arcs. Hence p≤1 for k=3 and p=0 for k=4,5. Any deletable matrix entry must be matched, since an unmatched one would be a removable arc. Its row and column must both have sum above k+1, since a line of sum k+1 supplies a sole-entry rectangle. Thus at most p entries can be deleted in passing to a minimal core.",
    "compute": "Start with k=5, where the bounds force m−kn=7 and q=5, so H has exactly 85 ones. Generate cores up to independent row and column permutations. For each G, force every one lacking a sole-entry rectangle into the matching and forbid every pair whose row and column both have sum k+1. Test whether the forced entries extend to a perfect matching of ones. For any hit, relabel that matching as the diagonal, output the off-diagonal row masks, check every deletion of fewer than k vertices, and give a blocker for every arc. Report an exclusion only for a completed core enumeration."
  }
}
