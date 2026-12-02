{
  "action": "team",
  "reason": "The empty research log calls for both a direct cone test and a way to find failures too narrow for a parameter grid. Dominance covers suffice: every other difference telescopes along a chain of covers.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a small-degree failure at rational parameters, a failure just above τ=σ, and a failure near τ=∞.",
    "why": "At x=1 the target vanishes. Every product containing a difference also vanishes there, whereas every product of normalized Jacks alone equals 1. Thus the exact degree-d membership test needs only products of total degree d containing at least one difference. At τ=σ the target is itself a generator, so a supporting functional tight there can detect an outward derivative.",
    "compute": "1. For n=3,4 and small degrees, enumerate the product cone in monomial coordinates and test every cover, starting with (σ,τ)=(0,1),(1/2,1),(1,2). 2. At rational σ, seek a dual functional L nonnegative on all product columns, zero on a cover difference at σ, and negative on its τ-derivative there; then find an explicit rational τ>σ with negative pairing. 3. Test τ=∞ using normalized e_{λ′} products; for tight dual functionals, check the first nonzero term in 1/τ. Certify any hit by giving rational L, verifying nonnegativity on every relevant product, and evaluating L on the explicit target exactly."
  }
}
