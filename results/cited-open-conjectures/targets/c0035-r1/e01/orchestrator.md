{
  "action": "deepen",
  "reason": "An explicit type C4 candidate gives a negative linear coefficient and a negative constant on odd stretches. Verify the character reduction for all t rather than relying on interpolation.",
  "hypothesis": {
    "idea": "In standard e-coordinates for C4, take λ=(5,5,5,5), ν=(11,10,8,6), and μ=(15,10,10,10). The predicted odd constituent is (t+3)(t+1)(t−1)/48, whose linear coefficient is −1/48.",
    "why": "The coordinate-sum deficit from tλ+tν to tμ is 10t. In either type C Weyl numerator, a signed permutation with a negative sign loses at least 2(5t+1) in coordinate sum, and reciprocal positive-root factors cannot restore that loss. Thus only ordinary permutations contribute. The remaining non-GL4 denominator factors give the character of Sym(Sym²((ℂ⁴)*)), whose irreducibles are duals indexed by partitions with all parts even, each occurring once.",
    "compute": "Extract the coefficient of e^{tμ} after multiplying the tensor character by the type C Weyl denominator. Moving each dual factor across Hom and cancelling det^{10t} reduces the answer to the sum of ordinary Littlewood–Richardson coefficients c^{t(6,5,3,1)}_{(5t),δ} over even-part partitions δ. By Pieri, count δ of size 10t interlacing t(6,5,3,1). Subtract the lower bounds (5t,3t,t,0): the four slacks sum to t, so their upper bounds (t,2t,2t,t) are automatic. For odd t the first three slacks must be odd and the fourth even, giving binom((t+3)/2,3)=(t³+3t²−t−3)/48, including zero at t=1. For even t all slacks are even, giving binom(t/2+3,3)."
  }
}
