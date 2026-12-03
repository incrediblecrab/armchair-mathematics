{
  "action": "deepen",
  "reason": "Symmetrize the second moments of an arbitrary gate, not the gate itself. This preserves the squared singleton sum exactly and retains Boolean constraints that a symmetric real-valued layer table loses. A bound by K·degree for any absolute K would settle P; sharp constant 1 is not needed.",
  "direction": "P",
  "hypothesis": {
    "idea": "For a uniform coordinate permutation π, set H(x,y)=E[f(πx)f(πy)]. Search for a dimension-free bound using the degree cutoff, positive semidefiniteness, and the Boolean inequalities bᵀHb≥1 for integer vectors b with odd coordinate sum.",
    "why": "The last inequality holds because each realization of ∑ₓ bₓf(πx) is an odd integer. It distinguishes signs from arbitrary unit vectors. In the Walsh expansion of H, the coefficient B(S,T) depends only on |S|, |T| and |S∩T|, vanishes if either size exceeds the degree, and satisfies ∑ᵢⱼ B({i},{j}) = (singletonSum f)². No symmetry assumption on f is required.",
    "compute": "Optimize that objective first with H(x,x)=1 and PSD, then add all three-point sign inequalities and separate odd-integer cuts on five-point configurations, Hamming chains and faces. Compare the certified upper bound divided by d as n grows at fixed d and as d grows. Recover exact dual certificates for the first cases where an odd-integer cut closes a gap; seek a formula in n,d for those certificates rather than extrapolating from numerical bounds."
  }
}
