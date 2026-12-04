{
  "action": "swarm",
  "reason": "Start with an exact small-case search, a construction search seeded by a non-star equality case, and a literature check. The quoted sentence reports a conjecture; the mathematical claim to test is the proposed maximum density.",
  "hypothesis": {
    "idea": "Search noninterval patterns both exhaustively and near the Fano equality case: in Z/7, take B to be the complement of {0,1,3} and F to be all sets missing at most one point.",
    "why": "Every nonzero residue occurs as a difference of two points of {0,1,3}, so any two omitted points lie in one translate of that triple. Thus F qualifies and has size 8 = 2^(7−4). This gives a concrete non-star construction to vary, not a counterexample.",
    "compute": "For small n, enumerate B up to affine equivalence and maximize the number of selected subsets, forbidding each pair whose intersection contains no translate of B, including self-pairs. Do not require F to be translation-invariant. Independently search larger cyclic difference covers and families of omitted sets whose pairwise unions fit in a translate of B's complement; check the cited literature for explicit candidates. Verify any strict win from its minimal family members: exhibit a translate in every pairwise intersection and count the upward closure exactly against 2^(n−|B|)."
  }
}
