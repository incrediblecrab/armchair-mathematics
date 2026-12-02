{
  "action": "deepen",
  "reason": "The log reports selected actions but no exhaustive library scan. A single sparse solve per table of marks gives exact derangement proportions for every maximal stabilizer, without needing character tables or class fusions.",
  "hypothesis": {
    "idea": "An untested maximal stabilizer of a simple group in the GAP Table of Marks Library has derangement proportion below 89/325.",
    "why": "Write M_ij = |Fix_{G/H_i}(H_j)|, and let w_j be the proportion of elements generating a subgroup conjugate to H_j. Burnside's lemma gives M w = 1: the mean number of fixed cosets is one in every transitive action. Thus δ(G/H_i) is exactly the sum of w_j over columns with M_ij = 0.",
    "compute": "Enumerate all available tables for nonabelian simple groups, solve M w = 1 by exact sparse triangular substitution, and test every maximal-subgroup row using 325δ < 89. Check the orientation against A₅ on five points (δ = 2/5). Report table and row counts and the smallest exact result. For any strict violation, identify H and independently certify the missing mass by summing [G:N_G(C)]φ(|C|)/|G| over the missing cyclic subgroup classes."
  }
}
