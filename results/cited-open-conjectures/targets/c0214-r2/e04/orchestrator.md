{
  "action": "extremes",
  "reason": "A hook with arms A and L has linear coefficient A!L!/(A+L+1)!, exponentially small when A=L. Test whether replacing the bottom tip by a shifted skew core changes its sign. Unlike extending two rows, this makes the third and later rows unbounded too.",
  "hypothesis": {
    "idea": "Take a connected core λ/μ with μ₁<λ₁ and top-right cell x. Prepend L single-cell rows aligned vertically above x, then append A cells to the right of the new top cell. Explicitly, prefix λ by (λ₁+L,…,λ₁+1) and μ by (λ₁+L−1,…,λ₁), then increase the new first part of λ by A.",
    "why": "A one-cell core gives the hook exactly. Larger cores change the distribution of the label at x without changing either long arm. Prioritize cores containing at least two diagonal cells, so the perturbation tests shifted geometry rather than just ordinary hooks.",
    "compute": "Use labels 1,…,t. From the refined core chain counts compute N(t,b)=Σ_{k,s} C_{k,s} binom(b−1,s−1) binom(t−b,k−s), the count with x labeled b. Conditioning also on the new top cell's label a gives F(t)=Σ_{1≤a≤b≤t} N(t,b) binom(t−a+A,A) binom(b−a+L−1,L−1). Start with λ₁≤6, L∈{8,12,16,24,32}, and A∈{L/2,L,2L}; cache the interpolation weights for each (k,s,A,L) across cores. Check the one-cell hook formula first. For any negative [t]F, report the extended partitions and independently certify the sign using their unrefined strict-chain counts."
  }
}
