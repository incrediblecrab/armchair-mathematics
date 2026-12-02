{
  "action": "deepen",
  "reason": "Test G=C₂⊕C₁₀². Here D(G)=20, so a length-39 sequence with N₂₀=0 refutes the conjecture. Conversely, exhaustive exclusion at this one length proves ℓ(G)=2 by the peeling bound already established.",
  "hypothesis": {
    "idea": "Pair equal binary labels in C₂³⊕C₅², then use single-endpoint constraints to discard exceptional pair-sum profiles before enumerating full sequences.",
    "why": "A counterexample's pair-sum multiset P must avoid ten-term zero sums. For any four XOR-zero singletons, the negative of their C₅² sum must also be missing from the eight-term sumset of P. With seven singletons, the seven quadruple sums determine all singleton values: their incidence matrix has determinant ±32, invertible modulo five.",
    "compute": "Enumerate ten-sum-free P modulo affine symmetry of C₅² through size 18. Exclusion at size 18 leaves only 17 pairs with five singletons or 16 pairs with seven. Enumerate singleton assignments satisfying the quadruple constraints. For each pair sum p, try a binary label b and endpoints a,p−a. For every odd singleton subset J with XOR b and C₅² sum u, reject the choice if either −u−a or −u−(p−a) is attainable using exactly (19−|J|)/2 other pairs. Discard a profile if any pair has no choice. Complete surviving assignments by indexed subset-sum DP; report an explicit multiplicity table and exact N₂₀=0 for any witness."
  }
}
