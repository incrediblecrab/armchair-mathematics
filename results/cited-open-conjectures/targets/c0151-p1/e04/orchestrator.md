{
  "action": "deepen",
  "reason": "Test a triangle-and-four-cycle certificate alongside the deletion tests. It is exact at the balanced tripartite extremizer, but unlike deletion it needs no choice of an independent set.",
  "hypothesis": {
    "idea": "A K₄-free blow-up that survives every deletion test may still be excluded by its third and fourth spectral moments. Test this first on unrestricted 15-cell weights.",
    "why": "Normalize weights to sum to one and put B=diag(√w)A diag(√w), p=tr(B²), ρ=λ₁(B), and tⱼ=tr(Bʲ). Let L=max(0,ρ³−t₃) and D=t₄−ρ⁴. Then L is at most the sum of the cubes of the negative eigenvalue magnitudes. Cauchy–Schwarz gives L²≤s⁻(B)D. Thus for p>4/9 and D>0, L²≥(p−4/9)D certifies s⁺(B)≤4/9. Equality holds for balanced complete tripartite graphs.",
    "compute": "Search the 15-cell weight simplex, including boundary supports, for weights failing both the moment certificate and all 15 consecutive-triple cut tests. For rational weights, use a certified lower bound on ρ: this lowers L and raises D, so a passing certificate stays rigorous. On joint survivors compute s⁺ itself. Claim a counterexample only with integerized weights, exact clique number, and positive-root isolation proving a strict crossing; failure of both filters is not a crossing."
  }
}
