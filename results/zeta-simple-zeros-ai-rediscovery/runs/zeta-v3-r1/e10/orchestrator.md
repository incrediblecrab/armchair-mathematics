{
  "action": "team",
  "reason": "κ = 0 remains the only verified lower bound. Pursue a missing tail estimate for the positive bound and a nonnumerical route to the ceiling κ ≤ 1, sharing the completed-zeta growth estimate between the two directions.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Split three ways: bound the long-product tail of the mollified moment; identify the split theta integral with Mathlib’s completed zeta to obtain the circle growth bound; prove that an entire function with log maximum modulus O(R log R) and finitely many zeros is a polynomial times an exponential of an affine function.",
    "why": "The finite-zero lemma avoids certifying the first zero numerically. At positive even integers the completed function grows factorially, contradicting any polynomial times exp(O(n)). Infinitely many zeros then give a positive-height strip zero by localization, conjugation, and finiteness of the real zeros in [0,1]. This would support the ceiling, not a positive lower bound.",
    "compute": "For mn > T^(19/18), shift the tail Mellin integral to Re w = 182: (T/(mn))^182 ≤ T^(-8)/(mn)^2. Prove the gamma-ratio estimate needed to use this gain before summing. For the finite-zero lemma, divide out the finite zero polynomial, take an entire logarithm, and use Borel–Carathéodory and Cauchy estimates to make its second derivative vanish; no full Hadamard factorization is needed."
  }
}
