{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. Rather than enlarge another shared core, test an asymmetric free product: nullity in two right-hand blocks determines which projective flats survive on the left. The two block sizes can grow at different rates while the number of flat types stays bounded at fixed rank.",
  "hypothesis": {
    "idea": "Test P = PG(a−1,q) □ (U_{s,n} ⊕ U_{h,m}) at ranks 9 ≤ a+s+h ≤ 17. Unequal block growth may produce a nonreal root in a rescaled limit of Γ.",
    "why": "Writing i for the left subset rank, k,l for the right subset sizes, and b=min(k,s)+min(l,h), the free-product rank is min(i+k+l,a+b). Thus a proper left flat survives exactly when k+l−b<a−i; with the full left side, the right side must be a flat. This threshold couples the blocks rather than treating them as independent summands.",
    "compute": "Index flats by (i,k,l). Inside a fixed flat, the multiplicity of an admissible lower type (j,u,v) is the Gaussian binomial G_q(i,j) times binom(k,u)binom(l,v). Use these counts in the exact incidence recurrence. Take q=2^d, n=s+c q^u and m=h+e q^v, varying positive prefactors and unequal nonnegative exponents. For each slope λ where leading terms of Γ(q^λ t) tie, divide by the largest q-power and test the limiting polynomial by exact Sturm count after removing powers of t. A nonreal limiting root warrants doubling q to locate a finite witness; certify it by reporting the parameters, exact H*, square-free degree, and whole-line Sturm count. A failed separator alone is not a hit."
  }
}
