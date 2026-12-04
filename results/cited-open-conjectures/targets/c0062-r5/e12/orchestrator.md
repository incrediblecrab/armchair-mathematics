{
  "action": "deepen",
  "reason": "The evidence favors positivity. Five-row targets are the first target length missed by the four-variable census, and horizontal-strip branching lets us test them using four-variable coefficients without a five-variable monomial expansion.",
  "hypothesis": {
    "idea": "Test every dominated pair with a four-row source and a five-row target at size 24, k=5, then at size 27, k=5,9. Compute full polynomials so the test reaches interior degrees as well as both edges.",
    "why": "Write μ=(η₁,η₂,η₃,η₄,s). In the coefficient of x₅^s Pη(x₁,…,x₄;t), a contributing Hall–Littlewood shape ν must interlace η. Thus νᵢ≥ηᵢ for i≤4, so ν₅≤s. Equality forces ν=μ, whose branching coefficient is 1. Increasing s therefore isolates each target by subtraction, without division.",
    "compute": "Initialize the s=0 layer from the four-variable table. For each μ=(η,s), compute Cλμ = Σρ (Hλ/Hρ) ψᴹ(λ/ρ) Cρη − Σν ψᴴᴸ(ν/η) Cλν. The first sum uses horizontal strips λ/ρ of size s at (q,t)=(t^k,t); the second uses horizontal strips ν/η of size s with length(ν)≤5 and ν₅<s. Use exact arithmetic and check the recurrence against the existing size-16, k=3 Pieri data first. Independently verify any negative coefficient by dual inversion and report λ, μ, k, d and the exact coefficient."
  }
}
