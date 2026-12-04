{
  "action": "deepen",
  "direction": "notP",
  "reason": "Determine whether bounded multiples of individual powers of the ternary candidate W can recover new vectors in a polynomial orbit by weak limits. This tests a cyclicity mechanism for W; it does not assume that sums of powers have the same limits.",
  "hypothesis": {
    "idea": "Every nonzero weak operator limit of bounded multiples of powers of W is a scalar multiple of Wᵏ for some k ≥ 0.",
    "why": "Pass to exponents converging 3-adically to b. Covariance with cylinder multipliers forces the limit to have the form g(a)f(a−b). If the limit is nonzero, commutation with W and ergodicity make g nonzero almost everywhere. Thus g(a+3ᵐ)/g(a) tends to 1 in measure, a restriction testable from the exact weights of W^(3ᵐ).",
    "compute": "Write vₘ(a)=∏_{i<3ᵐ}w(a+i). Commutation identifies g(a+3ᵐ)/g(a) with vₘ(a)/vₘ(a−b). After normalization, vₘ has three consecutive residue blocks with values +1, −1, and magnitude at most aₘ². Bound the measure on which translation by b changes block, and deduce that dist((b mod 3ᵐ)/3ᵐ,ℤ)→0. The base-three digit recurrence would then force b to be an ordinary integer. For integer b, use ergodicity to identify the multiplier and test boundedness for negative b."
  }
}
