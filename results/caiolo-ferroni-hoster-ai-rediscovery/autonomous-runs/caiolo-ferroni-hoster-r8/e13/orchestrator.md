{
  "action": "deepen",
  "reason": "The evidence favors the conjecture: all 12 deletion prefixes retained 13 distinct negative roots, and their total gap change was negligible. Test a family where two deletions jointly destroy many rank-two spans that survive either deletion alone.",
  "hypothesis": {
    "idea": "Over F₅ take Q=∑yᵢ², H=e₁⊥ and K=H∩(e₂+2e₃)⊥, using the standard dot product. Starting from mask 5, delete (A) all nonsquare-norm points in H∖K and (B) all isotropic points in K. The combined restriction retains isotropic points outside K and nonsquare-norm points inside K.",
    "why": "In span(e₂,e₃), A alone leaves both isotropic points [e₂±2e₃]; B alone leaves both nonsquare points [e₂±e₃]. Together they leave only [e₂−2e₃], so the plane ceases to be a flat span. The same interaction occurs in every image of this plane under the stabilizer of H and K.",
    "compute": "Test rank 14 first, then ranks 6–13, with A-only and B-only controls. Recompute which subspaces are spanned at every rank; use exact upper-flat multiplicities in BH*=R. Compare the square-free degree of H* with its Sturm count on (−∞,0), counting zero separately. Report a counterexample only with the explicit rank, polynomial and exact root-count deficit."
  }
}
