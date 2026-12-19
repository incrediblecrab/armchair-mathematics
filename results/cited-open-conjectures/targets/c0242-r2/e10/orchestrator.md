{
  "action": "deepen",
  "reason": "Six selected weights are the first support size beyond the completed five-site search. A prime just below the outermost weight’s distance from the opposite endpoint can expose five of the six sites at once, without assuming reflection symmetry.",
  "hypothesis": {
    "idea": "Search exhaustively for six-weight profiles at n=8193,…,8256, prioritizing the asymmetric cases missed by the reflected-pair search.",
    "why": "By reflection, take a selected site a with all six sites in [a,n−a]. For a prime n/2<p≤n−a, Lucas’s theorem makes only sites in [a,n−p] or [p,n−a] visible modulo p. If a+p is unselected, the residue class of a has nonzero coefficient. The four moment equations then require at least five distinct residue classes with nonzero coefficients, by Vandermonde invertibility. Among six such primes at least one leaves a unmatched: the six possible partners a+p are distinct, but only five other sites exist.",
    "compute": "For each n and a, try the six largest eligible primes, stopping after any p with a+p>n−a since that prime guarantees an unmatched anchor. In the two visible intervals, fix a and find five- or six-site subsets with all four moments zero modulo p by matching sums of pairs against pairs or triples. For five visible sites, compute their exact partial moments S₀,S₁: the missing site must be b=S₁/S₀, and S₀=0 rules out completion. If fewer than six primes exist and none guarantees an unmatched anchor, search the whole remaining interval [a,n−a] by the anchored pair–triple match. Verify every completed support with all four exact integer moments; report the precise range exhausted if none passes."
  }
}
