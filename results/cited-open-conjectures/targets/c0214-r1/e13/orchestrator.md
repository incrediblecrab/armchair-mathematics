{
  "action": "synth",
  "reason": "Both wide kernels in the log have exactly the staircase value at x=1/2: their coefficient sums are 8,388,608 = 2^23 and 64 = 2^(21−15), respectively. This suggests testing the observed staircase minimum using total mass and symmetric tails, without requiring every Bernstein coefficient to be nonnegative.",
  "hypothesis": {
    "idea": "For a connected core of width n, elevate K to degree D=2n−2 and write its coefficients as b_j without binomial factors. Test whether S=Σb_j is at least 2^(n−1) and every tail T_k=Σ_{|j−(n−1)|≥k}b_j is nonnegative.",
    "why": "The integral weight w_j=1/((D+1) binom(D,j)) increases with distance from the center. Summation by parts gives ℓ=S w_{n−1}+Σ_{k=1}^{n−1} T_k(w_{n−1+k}−w_{n−2+k}). The proposed inequalities therefore imply the sharp staircase bound ℓ≥2^n/(n binom(2n,n)); if universal, this proves all-degree nonnegativity by the log criterion.",
    "compute": "Check the degree bound and both inequalities on the existing width≤12 kernels first. For the mass test alone, use S=2^D K(1/2) and specialize the boundary recurrence at 1/2. If the tests pass, seek an induction for this scalar bound before tackling the tails. If one fails, rank wider relatives by the exact weighted expression for ℓ, not by the failed inequality alone. Certify any negative ℓ with explicit λ, μ and strict-chain counts."
  }
}
