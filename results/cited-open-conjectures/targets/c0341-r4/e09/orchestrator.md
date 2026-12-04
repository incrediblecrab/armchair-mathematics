{
  "action": "deepen",
  "reason": "The all-k exclusion fixes chain parities and requires every face to be shortest. At k=5, an exact search can remove both restrictions: each cap of H is two diamonds and a path in series, so it can be summarized by its behavior at two terminals.",
  "hypothesis": {
    "idea": "Some mixed-parity subdivision of H’s 16-vertex core has odd girth at least 13 but cannot be fractionally colored at 11/5.",
    "why": "It suffices to use chain lengths 1 through 11. Shorten longer even chains to 10 and odd chains to 11: both lengths allow every endpoint overlap. Any cycle using a shortened chain contains at least two other core edges, so if odd it still has length at least 13.",
    "compute": "Enumerate the 11^5 length assignments of one diamond, discarding internal odd cycles shorter than 13. Record the shortest even and odd terminal paths (capped at 13) and the exact feasible interval of terminal overlap. Compute the interval with 16 nonnegative membership-mask masses totaling 11, each vertex marginal 5: a length 2s requires overlap z≥5−s, and 2s+1 requires z≤s. Compose diamonds and the final path in series using three-terminal mask LPs and parity-distance addition. For identical distance profiles retain inclusion-minimal overlap intervals with witnesses. Test two cap signatures as the diagonals of the four-vertex seam: check the seven simple K4 cycles for odd girth and one 16-mask LP for joint feasibility. Pair overlap determines the entire separator law, so this tests every fractional scale. Reconstruct any infeasible witness and certify it on the expanded graph with integer weights W and exact independent-set optimum A satisfying 5W>11A."
  }
}
