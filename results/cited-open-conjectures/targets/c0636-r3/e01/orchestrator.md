{
  "action": "extremes",
  "reason": "Start with an exact scan. Reciprocity pairs degree k with D-k, where D=125n²-25n+4, and the coefficients through k=5n stabilize. These facts separate small coefficients near the ends from possible failures in the interior.",
  "hypothesis": {
    "idea": "Test small n exhaustively, then target the ranges where the first finite-n corrections enter.",
    "why": "For k≤5n the coefficient is p(k)-2p(k-1)+p(k-2), with p(t)=0 for t<0. At k=5n+1 this formula first loses a partition term; at k=25n+1 the first Gaussian numerator factor enters.",
    "compute": "For consecutive n starting at 1, truncate at D/2 and use exact integer arrays. Start with 1-q; multiply by 1-q^a for a=25n+1,…,30n using descending updates, then divide by 1-q^b for each entry of the list 2,…,5n,10n-1,15n-1 using ascending updates. Scan every computed coefficient except k=1 for negativity, and check that k=1 gives -1. Record the fully scanned n range. Verify any failure independently using q-Pascal recursion and report the exact (n,k,coefficient)."
  }
}
