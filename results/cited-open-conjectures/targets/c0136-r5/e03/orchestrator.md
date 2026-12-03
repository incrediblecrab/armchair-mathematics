{
  "action": "deepen",
  "reason": "A uniform upper bound would rule out every counterexample by excess and, with the existing witness, settle (g,p)=(21,7) without enumerating the partitions of 60. Only counterexamples by deficit would remain.",
  "hypothesis": {
    "idea": "Buryak's Gaussian n-point formula gives ν_p(D_g) ≤ floor(2g/(p−1)) for every p≥5.",
    "why": "The term of degree 2k+1 in ζ(z)=2sinh(z/2) has factorial denominator (2k+1)!, and Legendre's formula gives (p−1)ν_p((2k+1)!)≤2k. If the exponential contributes degree ℓ in (Σx)^3/24, its denominator 24^ℓℓ! costs at most ℓ/(p−1). The genus grading is g=ℓ+Σk, so these factors fit within the claimed bound.",
    "compute": "Verify the grading and denominator list in the exact formula. At fixed h=Σk, clear the determinant denominators in the permutation sum for P_n. Show their product is primitive modulo p, then use polynomiality of the summed component and Gauss's lemma to prove that cancellation costs no p-adic precision. Gaussian moments are integer double factorials; apply the same primitive-divisor argument to the final division by Σx at fixed genus. Handle n=1 separately via 1/(24^g g!). If all steps hold, combine the upper bound with the recorded e₇=7 witness to certify ν₇(D₂₁)=7."
  }
}
