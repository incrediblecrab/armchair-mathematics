[
  {
    "idea": "A low-rank counterexample may require gaps in the column indices. Search ranks 2 through 5 exhaustively up to a total gap budget.",
    "why": "One contiguous index list suffices: the Schur-alternant formula (2.5) expresses an arbitrary minor using a product of two Schur polynomials. The Littlewood–Richardson rule expands that product with nonnegative integer coefficients, so a negative coefficient must survive in some minor with rows I=(0,...,r-1).",
    "compute": "Set c_n(t)=P_{n+1,1}(t,1)=∏_{h=1}^n(n+1-h+h t). For each partition λ of size at most 20 with at most r parts, pad with zeros and take J=(λ_r,1+λ_{r-1},...,r-1+λ_1). Compute det[c_{i+j}(t)] over Z[t]. With S=sum(I)+sum(J), symmetry makes it enough to inspect degrees k≤S/2.",
    "progress_signal": "A negative integer at degree k certifies the coefficient of a^k b^(S-k) for the stated I,J. A clean run rules out every minor of these ranks with S-r(r-1)≤20, including minors with gaps on both sides."
  },
  {
    "idea": "A large common index shift may produce a negative coefficient near the pure-a or pure-b end of a consecutive minor.",
    "why": "At t=0 the entries are factorials. Dividing row i by (s+i)! and column j by s^j makes each constant entry tend to 1 as the shift s grows. The determinant therefore involves strong cancellation, and its positive constant term does not settle the signs of its next coefficients.",
    "compute": "Take I=(0,...,r-1), J=(s,...,s+r-1), s in {32,64,128,256}, and r in {4,8,12}. Multiply the factors of c_n(t) modulo t^9 and compute the determinant by exact truncated-series elimination over Q. All leading pivots are units: the order-r constant determinant is ∏_{j=0}^{r-1} j!(s+j)!.",
    "progress_signal": "Report (s,r,k) and the exact negative integer for any hit at 1≤k≤8; its b-exponent is r(s+r-1)-k. A clean run excludes those edge coefficients at both ends without computing the interior."
  },
  {
    "idea": "Look for a negative interior coefficient in odd-shift consecutive minors of order 6, 10, or 14, where parity forces a subtraction in symmetric coordinates.",
    "why": "Write u=a+b and v=ab. At u=0 every odd moment vanishes. For odd shift and r≡2 mod 4, ordering indices by parity gives a block determinant equal to minus a square. The effect is visible already at shift 1, order 2: the minor is 2u^4+4u^2v-v^2, yet its a^2b^2 coefficient is 19. The question is whether the subtraction ever outweighs the positive contributions.",
    "compute": "Use shifts s in {1,3,5,7,9}, with I=(0,...,r-1), J=(s,...,s+r-1), and S=r(s+r-1). Pair factors h and n+1-h in (8.4): their product is h(n+1-h)u^2+(n+1-2h)^2v; retain the middle linear factor when n is odd. Compute the determinant at u=1,v=z over Z[z], obtaining coefficients γ_j. Recover each original coefficient exactly as C_k=Σ_{j=0}^k γ_j binom(S-2j,k-j) for 0≤k≤S/2.",
    "progress_signal": "Inspect C_k from the center outward. Only a negative C_k, reported with r,s,k and its integer value, is a counterexample; a negative γ_j alone is not."
  }
]
