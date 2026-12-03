{
  "action": "deepen",
  "reason": "Size 16 is the first unresolved size. The evidence favors positivity, but the last round did not complete that sweep. A target-dependent cancellation makes the exact all-k test cheaper without changing any coefficient being tested.",
  "hypothesis": {
    "idea": "Every remaining size-16 pair passes the all-k certificate after cancelling one factor of 1−t per target row.",
    "why": "For A=[Pμ(t)]Jλ(q,t), the identity A=bμ(t)(K⁻¹H)μλ gives (1−t)^ℓ(μ) | A in ℤ[q,t]. Set R=A/(1−t)^ℓ(μ) and m=16−ℓ(μ). Then Cλμ(k)=R(tᵏ,t)/(1−t)^m exactly. For m>0 the band and gap tests need differences only through order m−1; for m=0 direct substitution suffices.",
    "compute": "Devote the round to size 16. Enumerate strict-length, strict-prefix pairs left after certified reductions. Cross-check k=2,3 by Gram–Schmidt, then apply finite-k division and the all-k band/gap certificate to each R using its own t-degree. A negative forward difference is inconclusive: report a counterexample only after independently reproducing a negative [tᵈ]C for explicit λ, μ, k, d. If the sweep is incomplete, report the certified and unresolved pair counts."
  }
}
