[
  {
    "idea": "Test the equal-exponent integral I = ⟨τ_d^p⟩_g for p = 5, 7, 11, 13, with g = p(p−1)/2 + 1 and d = (3p−1)/2.",
    "why": "The conjectured exponent is p, but Holmes's upper bound is p+1. In the sum over all labelled p-point exponent tuples, cyclic rotation gives every nonconstant tuple an orbit of size p. The dimension condition leaves exactly one constant tuple: (d,…,d). Thus a single residue isolates this particular integral.",
    "compute": "Set S(h,n) = A_{h,n}(1,…,1). Compute it over the rationals using the specialized n-point recurrence: (2h+n−1)S(h,n) = n³S(h−1,n)/12 + (1/(2n)) Σ_{j=1}^{n−1} binom(n,j)j²(n−j)² Σ_{b=0}^h S(b,j)S(h−b,n−j). Use S(h,1)=1/(24^h h!) and S(−1,n)=0. Only n≤p and h≤g are needed.",
    "progress_signal": "Report r = p^(p+1) S(g,p) mod p. Holmes's bound makes every scaled summand p-integral, so r = p^(p+1) I mod p exactly. A nonzero r certifies ν_p(I)=−(p+1); zero rules out this particular witness."
  },
  {
    "idea": "Test two marked points with 2a+1 = p². For p = 5, 7 and g = p(p−1)/2 + j, 0≤j<(p−1)/2, take a=(p²−1)/2. The first p=7 candidate is ⟨τ_24² τ_2^14⟩_21.",
    "why": "Each distinguished mark contributes (p²)!! to the normalization in Eynard–Mitsios (2-44). Together these factors contain p+3 powers of p, while the conjecture allows only p. This targets a specific possible failure of cancellation; the normalization alone is not evidence of an excess.",
    "compute": "Enumerate partitions λ of 3g−p² and compute ⟨τ_a² ∏ᵢτ_{λᵢ+1}⟩_g. This gives every admissible completion of the two marks, with residual partition weight at most 20. Use memoized DVV on the smallest exponent, grouping identical marks with their multiplicities, and the two-point formula (1-8) for two-point leaves.",
    "progress_signal": "Retain the tuple and reduced fraction for each maximum. A reduced denominator divisible by p^(p+1) is a counterexample; if none occurs, the entire two-distinguished-mark family is excluded at these parameters."
  },
  {
    "idea": "Look for a deficit rather than an excess at the jumps (g,p)=(12,7) and (15,11), where the predicted exponents are 4 and 3.",
    "why": "At both jumps Holmes's upper bound equals the conjectured exponent. The only possible failure is that no admissible descendant attains it. Unlike an excess, a deficit requires a certificate covering every tuple.",
    "compute": "Enumerate all partitions λ of 3g−3 and evaluate I_λ=⟨∏ᵢτ_{λᵢ+1}⟩_g by exact memoized DVV. These are precisely the top-degree tuples up to permutation: 10,143 and 53,174 partitions, respectively. With T=T_{2g}, accumulate C=gcd(T,{T I_λ}); all inputs are integers and D_g=T/C.",
    "progress_signal": "A single T I_λ nonzero modulo p proves equality for that pair and permits an early stop. Otherwise finish the enumeration and report T, C, and the partition count: p dividing the final C certifies a strict deficit."
  }
]
