{
  "action": "extremes",
  "reason": "The earlier searches tested square resonances. At (g,p)=(50,5), the recursion divisor 2g+n−1 reaches 125 for n=26. The conjectured exponent is 25, while ν₅(T₁₀₀)=31. This gives six possible excess exponents to test.",
  "hypothesis": {
    "idea": "Search the entire family I_k=⟨τ₂^k τ_{148−k}⟩₅₀, 0≤k≤146, for ν₅(I_k)<−25. The resonant member is k=25, but a neighboring k could expose an excess that it misses.",
    "why": "Every tuple is eligible: its degree is 148+k=3·50−3+(k+1). Unlike a weighted evaluation, each hit immediately identifies a single correlator.",
    "compute": "Use the Witten–Kontsevich KdV recursion with only t₀,t₂ active to compute the two-point coefficients J_k=⟨τ₀ τ_{149−k} τ₂^k⟩₅₀, restoring the Taylor factor k!. String and dilaton give I₀=J₀ and I_k=J_k−k(98+k)I_{k−1}. Compute reduced denominators exactly and independently verify any exponent above 25. If none exceeds 25, rule out excess only for this family."
  }
}
