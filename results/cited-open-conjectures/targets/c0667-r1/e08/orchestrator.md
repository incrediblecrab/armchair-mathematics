{
  "action": "deepen",
  "reason": "The edge screen can cover every tree without classifying nodal sets. This could close orders 35–41 using the existing bucket certificates and focus new computation on genuinely unresolved cases.",
  "hypothesis": {
    "idea": "Every tree has an edge whose two cut limbs both have spectral radius at least λ₂(T).",
    "why": "At each vertex v, interlacing gives ρ(T−v) ≥ λ₂(T). Direct an arrow from v toward a component attaining ρ(T−v). Following arrows must produce a cycle, and in a tree it can only be two opposite arrows on one edge. The two selected components are exactly its cut limbs. This includes equality at a vertex center.",
    "compute": "Audit the 35–41 bucket rejections using λ₂ ≤ min(r₁,r₂), not strict inequality. With certified U ≥ G_n, proving λ₁ ≥ min(r₁,r₂)+U suffices to exclude a strict improvement, even at equality. Reuse those certificates first, fill uncovered order splits at 21–34, then run the same screen at 42–49. For any surviving non-comet, isolate its top two roots by rank and compare its gap against every same-order comet."
  }
}
