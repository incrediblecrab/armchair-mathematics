{
  "action": "blueprint",
  "reason": "The witness K = T₁₀ × T₁₀ in dimension 20 gives a strict counterexample. The final comparison reduces to 22355476 > 22020096; the geometric identities remain to be certified in Lean.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Use the coordinate-block isometry to place the product in E 20. Prove Π(K×L) = (|L| ΠK) × (|K| ΠL), where the volume factors act by dilation. Taking volumes gives R(K×L) = R(K)R(L).",
    "why": "For unit u, slicing into intervals parallel to u identifies projectionVolume K u with the right derivative at zero of |K| − |K ∩ (K+t u)|: a fiber of length ℓ loses min(t,ℓ), and the projected boundary is null. Overlap volumes factor for Cartesian products, giving the product support formula. For Tₙ the overlap is explicitly a translate of (1−t c)Tₙ for small positive t, with c = (Σᵢ|uᵢ| + |Σᵢuᵢ|)/2, by intersecting the coordinate and sum inequalities.",
    "compute": "Since |Tₙ| = 1/n!, its projection body is Zₙ/(n−1)!, where Zₙ = [0,1]ⁿ + [−1,0]·(1,…,1) has support function c. Partition Zₙ by which of 0,x₁,…,xₙ is minimal: each of the n+1 pieces is a determinant-one-in-absolute-value image of the unit cube, with overlaps null. Thus R(Tₙ) = (n+1)nⁿ/n!. Consequently R(K)/R(T₂₀) = 121·binom(20,10)/(21·2²⁰) = 22355476/22020096 > 1."
  }
}
