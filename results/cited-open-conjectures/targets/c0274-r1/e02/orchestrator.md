{
  "action": "deepen",
  "reason": "The 48 coextension matches all used b₁=b₂=0. That forces both Jacobi matrices to split into four blocks, so none of those tests constrains terms that vanish when either weight is zero.",
  "hypothesis": {
    "idea": "A nonrealizable two-parallel-pair coextension may violate (1) when both duplicated directions couple the four sign blocks.",
    "why": "Keeping the same 24 seeds and changing only the weights isolates the effect of the omitted entries. Distinct nonzero weights also keep every predicted infinity factor active over the rationals.",
    "compute": "In label order (1,…,8,1′,2′), use the reciprocals of (2,3,5,7,11,13,17,19,23,29) and their cyclic shifts. Compute U from covectors and the RHS independently from flat ranks and Möbius functions. Compare det V[U,U]/det V with the RHS modulo 1000000007, checking that det V and every denominator are units; use another prime if needed. One unequal residue certifies rational inequality. For a hit, retain the full labeled chirotope, infinity label, nonrealizable seed minor, weights, prime, both determinant residues and the RHS residue. If all agree, report only agreement at those specializations."
  }
}
