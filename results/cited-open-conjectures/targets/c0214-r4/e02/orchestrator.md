{
  "action": "deepen",
  "reason": "A one-cell attachment admits an exact sign test for every arm length, not just L≤96. Applying it to skew cores tests infinitely many shapes per core and can detect a negative coefficient that first appears at a very large L.",
  "hypothesis": {
    "idea": "A skew core with several minima or maxima may acquire a negative linear coefficient when a long row is attached at its top-right cell. Take b=C₁, λ=(b+L,C), μ=(b,ν), where ν⊆C and ν₁<b. The new row meets the core C/ν in exactly one column.",
    "why": "Let n=|C/ν| and let h(k,j) count surjective weakly increasing core fillings by 1,…,k with top-right cell of rank j. Writing (a)_r for the rising factorial, the candidate exact formula is [t]P = Σ_{k,j} h(k,j)(−1)^{k−1}j(k−1)! / ((k−j)! (L+k−j)_{j+1}). Thus multiplying by the positive denominator (L)_{n+1} gives a polynomial in L of degree at most n−1. Its sign can be decided on all positive integers.",
    "compute": "Verify the formula by subtracting forbidden fillings from the unconstrained row-times-core product: for core corner value x in 0,…,t−1, the forbidden row count is binom(t−1−x+L−1,L). Group by (k,j) and apply Vandermonde. Enumerate connected skew cores in increasing size, compute h by strict ideal-chain DP, and test the cleared polynomial: discard those with nonnegative coefficients in L−1; otherwise isolate real roots exactly and check the integer ranges between them. For any negative integer witness, independently compute the interval chain counts c_k and report λ, μ and the exact sum Σ(−1)^{k−1}c_k/k."
  }
}
