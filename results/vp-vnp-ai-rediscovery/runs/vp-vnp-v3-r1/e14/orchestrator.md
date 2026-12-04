{
  "action": "extremes",
  "reason": "Test whether the number of repeated witness variables matters, or whether the real obstacle is ambiguity in their exponents. A cyclic substitution should handle arbitrarily many repetitions when each variable has one allowed positive exponent. There is also a sharp rank test for why the same method cannot handle two positive exponents in general.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove a field-independent polynomial simulation when every witness exponent in every supported monomial belongs to {0,dᵢ}, for fixed positive dᵢ that may differ by variable.",
    "why": "Choose a prime N larger than the witness arity r and every dᵢ. In F[t]/(tᴺ−1), substitute yᵢ=t^(dᵢ⁻¹ mod N). A monomial using j witness variables lands in slot j since j≤r<N. Its Boolean sum has multiplier 2^(r−j), so a weighted readout is exact, including in characteristic two. No roots of unity or division in F are needed.",
    "compute": "Compile cyclic convolution into `Computes` with O(sN²+N) gates for an s-gate verifier; Bertrand's postulate keeps N linear in the verifier budget after ignoring unused exponents. Then prove the limit for exponents {0,1,2}: index rows and columns by squarefree monomials and take the Boolean sum of their product. The matrix is [[2,1],[1,1]] tensor-powered r times, hence has rank 2^r over every field. Any fixed finite-dimensional algebra substitution with linear readout factors this matrix through that algebra, so it needs dimension at least 2^r. This rules out that simulation method, not general circuits."
  }
}
