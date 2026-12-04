{
  "action": "deepen",
  "reason": "For holes supported on a set X of size d+2, Cauchy–Davenport rules out a counterexample at every prime modulus. Kneser’s theorem then identifies which composite-modulus patterns can escape the same proof.",
  "hypothesis": {
    "idea": "Test whether the 2^d bound holds on every support X of size d+2 by coloring X with three colors so that no trace E_t = X ∖ (D+t) is monochromatic. Assign the colors the three nonzero columns of F₂². Every trace then spans F₂², so each coset of the resulting four-word code contains at most one selected hole.",
    "why": "Give one point x a unique third color. For any nonempty collection T of traces avoiding x, put Y = ⋃_{t∈T} E_t and A = X ∖ Y. Then x∈A and A−T⊆D. At prime modulus, Cauchy–Davenport gives |A|+|T|−1≤d, hence |Y|≥|T|+1. By the hypergraphic forest criterion, one can choose a pair from each trace avoiding x so that the pairs form a forest. Two-color that forest; traces through x already see two colors because every trace has size at least two.",
    "compute": "Target n=33 and 35. A failed forest criterion requires |A|+|T|≥d+2. Kneser then forces A−T to have a nontrivial stabilizer H and |D ∖ (A−T)|≤|H|−2. Generate D from such unions of H-cosets plus at most |H|−2 extra points. Discard a support if any root passes the forest criterion, then test the remaining traces for three-colorability directly. Only for a noncolorable support run the exact full-mask clique search; report a counterexample only with verified pairwise compatibility and total weight greater than 2^d."
  }
}
