{
  "action": "swarm",
  "reason": "Start at k=r, where the conjecture first applies, but sample k=r+1 too: success at one length does not imply success at the next. Use independent searches so a negative result for one family does not rule out others.",
  "hypothesis": {
    "idea": "Search three regimes: binary sequences whose column matrix has no kernel vector of weight 2k; perturbations of the standard lower-bound sequence 0^(kq−1) ∏ e_i^(q−1) at q=3,4; and sequences on small, affinely dependent supports with optimized multiplicities.",
    "why": "The binary formulation captures indexed subsequences exactly. The lower-bound construction is already one term short of a counterexample, while dependent supports test obstructions that a basis construction misses.",
    "compute": "Require length L=kq+r(q−1). For each candidate S compute Boolean reachability of (cardinality, group sum) over its indexed terms, starting at (0,0) and taking or skipping each term. It suffices to track cardinalities through d=r(q−1): a kq-term zero sum exists exactly when (d,sum(S)) is reachable by the omitted terms. Retain the explicit multiplicities and exact unreachable target for any hit; a zero count modulo a prime is not a certificate."
  }
}
