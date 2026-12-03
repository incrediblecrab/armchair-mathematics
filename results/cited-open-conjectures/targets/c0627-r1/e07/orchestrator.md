{
  "action": "deepen",
  "reason": "Target the unresolved twists at h=12. Every occupied cap is odd, so fixing the parity of the selected counts leaves the same half-capacity matrix for every parity mask. This makes it possible to test all twists, not just sampled ones.",
  "hypothesis": {
    "idea": "Search the remaining 18-cell heavy sets at q=16, r=k=6, starting with nine caps of 15, three of 11, and six of 3. Test whether any twist g_i ↦ g_i+8H_i eliminates every 96-term witness.",
    "why": "Write X=D+2Y with D binary. Since M=4B+3, the bound is always 0≤Y≤2B+1. If G has columns g_i, only masks in K=ker([1;G] mod 2) can work. A twist matters only through the linear map L:K→F₂⁶ given by L(D)=HD, and every such map extends to a twist.",
    "compute": "Skip placements with an even witness. For each D in K, compute the set S_D of a in F₂⁶ for which integral margin flow admits Y of size (96−|D|)/2 with GY≡−GD/2+4a mod 8. Cache feasible half-margins by size. If any S_D is all of F₂⁶, that placement is closed for every twist. Otherwise solve the exact constraints L(D)∉S_D for every D. If satisfiable, extend L to explicit cell shifts and verify N₉₆=0 by an independent exact count; if unsatisfiable, retain the conflicting masks as a closure certificate."
  }
}
