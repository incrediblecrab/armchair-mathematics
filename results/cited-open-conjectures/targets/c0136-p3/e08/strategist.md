[
  {
    "idea": "Test for a 5-adic excess in the five-mark sector at genus 23, starting with ⟨τ₂τ₇τ₁₂τ₂₂τ₂₈⟩₂₃.",
    "why": "The five exponents sum to 71, four sit at jumps of (2a+1)!! at multiples of 5, and the first-KdV multiplier is 2g+n−1=50. The Eynard–Mitsios formula can test whether those denominator factors survive in a complete integral, rather than in one recurrence term.",
    "compute": "For n=5, g=23, use (3-21) and (3-27) to precompute the rational Schur coefficients b_μ defined by W_λ I_λ=Σ_μ b_μ K_{μ,λ}, where W_λ=∏ᵢ(2λᵢ+1)!!. Only r=0,…,6 enter. For each partition λ of 71 into five parts ≥2, set h=ν₅(W_λ)−11. Only dominating μ with ν₅(b_μ)<h need a Kostka calculation: all other contributions vanish modulo 5ʰ after clearing denominators. Sum the surviving contributions before testing.",
    "progress_signal": "A sum of valuation <h identifies an explicit λ; report its reduced integral with denominator divisible by 5¹². If every sum vanishes at the stated precision, the entire five-mark sector is excluded, not just the starting tuple."
  },
  {
    "idea": "Test Iₘ=⟨τ₃τ₄τ₅τ₇ᵐ⟩₂ₘ₊₄ at m=13,18,23, prioritizing m=23.",
    "why": "Here q=m+2 and 2g+n−1=5(m+2). At m=23 the multiplier is 125, Holmes allows exponent 31 versus the conjectured 25, and each of the 23 repeated marks contributes a factor 15 to its double factorial. The three distinct exceptional marks avoid both the equal-mark cyclic test and the τ₂-pivot mechanism in the log.",
    "compute": "Use the Witten–Kontsevich KdV flows on the slice with only x=t₀, t₅ and t₇ active. Write F=Σ_g zᵍF_g in exponential times. Starting with u=Fₓₓ=x at t₅=t₇=0, compute the standard two-point differential polynomial Ω₃,₄=∂ₜ₃∂ₜ₄F on this slice, retaining t₅ only to first order and t₇ through degree 23. Then Iₘ=m![z²ᵐ⁺⁴ t₅t₇ᵐ]Ω₃,₄ at x=0. One exact expansion tests all three parameters; the factorial restores labelled marks.",
    "progress_signal": "Report m and the reduced fraction if ν₅(Iₘ)<−(m+2). Otherwise the three exact valuations show whether increasing the KdV multiplier from 75 and 100 to 125 actually brings the complete integral closer to excess."
  },
  {
    "idea": "Test for a global deficit at (g,p)=(19,13) by separating tuples with a 13-adic unit DVV pivot from those without one.",
    "why": "Holmes gives the exact ceiling 3, so deficit is the only possible failure here. The smooth-curve automorphism bound cannot supply the missing lower bound: 84·18<13³. A single exponent-3 witness settles equality, but the unit-pivot test can also certify deficit if there is no witness.",
    "compute": "First compute 13³I mod 13 by normalized labelled DVV for every tuple with all aᵢ≥6. These have at most ten marks since Σ(aᵢ−1)=54. If all vanish, visit the remaining partitions of 54 in increasing mark count. Pivot on a smallest a≤5, so (2a+1)!! is a unit. Until the first nonzero residue, every same-genus merge vanishes by the earlier checks. Thus only the scaled sum of lower-genus terms is needed: the genus-18 nonseparating term and separating genus pairs (1,18), (6,13), (7,12), with labelled multiplicities. All other stable splits fall below exponent 3 by Holmes.",
    "progress_signal": "The first nonzero residue yields a specific equality witness, not a counterexample. If both stages vanish throughout, retain the residue counts by length across all 386,155 partitions: the unit-pivot induction then certifies ν₁₃(D₁₉)≤2<3."
  }
]
