{
  "action": "deepen",
  "reason": "At d=20 and 24, cutting only the fiber over 6 narrowed the closest root pair relative to the uncut control. Varying that fiber’s density at fixed rank tests whether the pair moves closer still, without confusing the effect of the cut with crowding as the degree grows.",
  "hypothesis": {
    "idea": "The closest pair may collide at a fiber density missed by the full-versus-half comparison. Test densities 0, 1/4, 1/2, 3/4 and 1 while leaving every other fiber unchanged.",
    "why": "Two independent binary forms realize all five densities as explicit matroids. Splitting off their common kernel leaves a six-bit quotient, so the existing exact recurrence applies. The half-density and full-density cases provide matched controls.",
    "compute": "Use S={4,5,6,7,8,9,10} and zero-offset thin T={1,11,14,15}. Write F₂ᵈ=D₀⊕F₂². In fiber 6 retain D₀×A, with A the first j entries of (00,01,10,11), j=0,…,4. First reproduce the d=20,24 controls, then test d=28,29,32,33,40,41 to cover both parities. At each fixed d, isolate the ordered Γ-roots exactly and track the same indexed gaps across densities, not just the minimum. If Γ(0)>0 and the negative Sturm count falls below the square-free degree, recompute Γ independently from flags and report the explicit (d,j), polynomial and exact count."
  }
}
