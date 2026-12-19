{
  "action": "deepen",
  "reason": "At s=10, test every biplane support admitting an automorphism of order 11, without a catalogue. This symmetry costs no signing solutions: over F₂, summing the 11 translates of any solution gives an invariant solution because each signing equation has right-hand side 1.",
  "hypothesis": {
    "idea": "A signable (56,11,2) support can be found as one fixed directed factor of K₁₁ and four compatible translation orbits of 11 factors each.",
    "why": "A nonidentity order-11 automorphism cannot fix an incident point and line: it would fix all 11 neighbors of both, then the whole connected incidence graph. Two fixed points would force their two common lines to be fixed. Thus there is exactly one fixed point, since 56 ≡ 1 mod 11. Use it as the base row; its 11 columns are cycled regularly. Among the 45 required factors, the fixed-factor count is 1 mod 11. Every fixed factor is a constant-step cycle on F₁₁ up to reversal, and distinct such factors share no edges, so exactly one is fixed. Rescale its step to 1.",
    "compute": "Enumerate permutations p of F₁₁ with no cycles of length 1 or 2, modulo translation and inversion. Write p_t(x)=p(x−t)+t. Retain p only if it agrees exactly once with each of x↦x+1 and x↦x−1, and exactly once with each of p_t and p_t⁻¹ for every nonzero t. Join surviving orbits p,q if p agrees exactly once with each of q_t and q_t⁻¹ for all 11 shifts. Search for a 4-clique. For a hit, lift all 45 factors to a binary 112×112 matrix A and certify row and column sums 11 and AAᵀ=10I+J−P with P a fixed-point-free involution. For a miss, report orbit and clique counts; it excludes only order-11 symmetry."
  }
}
