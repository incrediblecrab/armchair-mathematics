{
  "action": "team",
  "reason": "Close the gaps below size nine and test size eleven exhaustively, while using a cheaper exact test to reach larger shapes. None of these searches repeats the size-nine or size-ten computations.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: all degrees and all k for (1) the unverified cases at n≤8 and (2) every pair at n=11; (3) degrees 0≤d≤12 for every pair at n=12,13,14 and every k.",
    "why": "The third search needs only k=1,…,13. Modulo q^13, every k≥13 gives t=q^k=0, so both the scalar product and the cell product agree with their t=0 values. The Schur Gram matrix at q=0 is the identity, so its Gram–Schmidt pivots are invertible in the truncated series ring.",
    "compute": "For the first two searches use the established all-k certificate; at n=11 use a 56×67 interpolation grid, CRT product greater than 2·2^11·(11!)², and differences through total order ten. For the third, form the Schur Gram matrix from (2.1) modulo q^13, orthogonalize in increasing dominance-compatible order, and multiply by the normalized cell product from (1.1). If any search flags a negative, identify explicit μ, λ, k, d and independently recompute the actual coefficient. A negative Newton difference alone does not count."
  }
}
