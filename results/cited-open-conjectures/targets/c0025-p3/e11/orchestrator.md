{
  "action": "deepen",
  "reason": "The Tits stabilizers of types A₆.2² and 5²:4A₄ need no fusion: both miss orders 13 and 16. Their normal series bound 2-element orders by 8, so the missed classes already give δ ≥ 2/13 + 1/4 > 89/325. A better target is unitary nonsingular-line actions where several determinant corrections can contribute at once.",
  "hypothesis": {
    "idea": "Test PSUₙ(q) on nonsingular lines for composite n with gcd(n,q+1)>1, prioritizing cases where that gcd has several divisors.",
    "why": "A norm-one eigenvalue yields a nonsingular fixed line exactly when its partition has a part 1. Filtering those partitions and then imposing determinant one gives an exact coefficient formula. Only character orders dividing gcd(n,q+1) contribute; prime-dimensional tests do not capture their combined effect.",
    "compute": "For each prime power q ≤ 32 and 4 ≤ n ≤ 36 in this family, form A(z)=Σλ z^|λ|/C₁(λ), using the unitary centralizer weights in the log. Form B(z) by restricting that sum to partitions with no part 1, and put R=B/A. Compute δ as the coefficient of zⁿ in R(z)^(q+1)/(1−z) + Σₑ φ(e)(∏_{ζᵉ=1}R(ζz))^((q+1)/e), summing over e>1 dividing gcd(n,q+1). The first term is the trivial determinant character; the unrestricted series for each nontrivial character is 1 by determinant equidistribution. Use exact arithmetic and compare 325δ with 89. For any hit, independently sum the missed determinant-one class weights at that specific (n,q); otherwise report the exact sweep minimum."
  }
}
