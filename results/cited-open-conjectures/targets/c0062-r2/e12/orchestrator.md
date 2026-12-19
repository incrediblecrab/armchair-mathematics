{
  "action": "deepen",
  "reason": "The evidence favors positivity: every size through 16 reportedly passes for all k. Size 17 is the first unresolved size, and the near-column calculation suggests a way to make its exhaustive test cheaper.",
  "hypothesis": {
    "idea": "Test every remaining size-17 pair for all k, first stripping the positive target factor Gμ=bμ/(1−t)^ℓ(μ)=∏ᵣ[mᵣ(μ)]ₜ!.",
    "why": "Writing D=(K⁻¹H)μλ gives Cλμ(k)=Gμ D(tᵏ,t)/(1−t)^(17−ℓ(μ)). Testing D instead of GμD lowers the t-degree bound by Σᵣ binom(mᵣ(μ),2) and thus reduces the finite-k and band checks. Positivity of the stripped quotient suffices; negativity does not.",
    "compute": "Apply the established prefix, column and justified complement reductions. Run the finite-k, divisibility and band/gap certificates on D, restoring Gμ wherever the stronger test is inconclusive or fails. Cross-check k=2,3 by power-sum Gram–Schmidt. For any proposed failure, give (λ,μ,k,d) and independently reproduce the exact negative [tᵈ]Cλμ(k) with Gμ included."
  }
}
