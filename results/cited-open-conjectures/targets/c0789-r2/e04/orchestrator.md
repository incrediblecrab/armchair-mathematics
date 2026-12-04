{
  "action": "deepen",
  "reason": "At s=8, the smallest unresolved parameter, the signed K₉ factor search is an exact-cover problem with 1,008 constraints. It tests all supports without assuming symmetry or relying on a biplane catalogue.",
  "hypothesis": {
    "idea": "A signed-factor exact cover of K₉ yields a nearly 3-gon with parameters (3,8). Fix a reference direction on each edge. Give each pair of adjacent edges one token and each pair of disjoint edges two tokens, labeled + and −. A directed spanning 2-factor covers the token for each adjacent pair it contains; for each disjoint pair it contains, it covers the token labeled by the product of the two edge signs.",
    "why": "Exact coverage makes adjacent edge rows meet once beyond their shared base column; flow conservation at their common vertex gives the required sign cancellation. Disjoint edge rows meet twice, with opposite sign products. Each edge occurs in seven factors because its 14 adjacent-edge tokens are covered two at a time. Thus the quotient matrix has weight nine and orthogonal rows. There are 252 adjacent tokens and 756 disjoint tokens; each factor covers 36, so a cover selects exactly 28 factors.",
    "compute": "Enumerate the 40,432 directed spanning 2-factors modulo whole-factor reversal. Run exact cover with minimum-domain branching, pinning one factor in four separate cases: cycle types 9, 6+3, 5+4, and 3+3+3. These exhaust the possibilities up to vertex relabeling. For a solution, emit the 28 cycles, lift to the 74×74 incidence matrix A, and verify all row and column sums are 9 and AAᵀ=8I+J−P for the antipodal pairing P. For an exclusion, require completed searches in all four cases; a timeout leaves s=8 open."
  }
}
