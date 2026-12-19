{
  "action": "deepen",
  "reason": "Test the 18-cell b=34,35 frontier by branching on cells saturated by an actual witness. This can rule out many deficit placements with one flow, while leaving any failure of the even-count test available for exact verification.",
  "hypothesis": {
    "idea": "Every 18-cell cap matrix at b=34 or 35 admits a 96-term witness with all selected counts even. Such a witness also survives every +8 twist.",
    "why": "On the occupied cells put U=2⌊M/4⌋+1. The half-cap matrix ⌊M/2⌋ equals U minus one on a set D. Since Σ⌊M/2⌋≥(186−18)/2=84 and ΣU=2b+18, at most d=2b−66 cells are decremented: two at b=34, four at b=35. By monotonicity it suffices to test exactly d decrements.",
    "compute": "Start with b=34. For each symmetry-reduced U, seek a 48-term zero-sum profile Y modulo 8 by exact margin flow under the current decrements. If Y exists, any failing extension must decrement a previously undecremented cell with Y_i=U_i; branch only on those cells and deduplicate decrement sets. A witness at depth d closes that leaf. If no Y exists, extend D to size d and form the explicit threshold matrix M*=2(U−1_D)+1 on the support, zero elsewhere. Test all 96-term margins modulo 16 on M*. Only report a counterexample if every margin pair has a violated cut; absence of an even witness alone is not a certificate."
  }
}
