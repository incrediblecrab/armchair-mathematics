{
  "action": "team",
  "reason": "The known negative Schur coefficient occurs only four degrees below the leading term. That makes the high-degree tail cheap to test in larger rank, but the staircase alone does not test whether changing a gap can expose a negative monomial coefficient.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: fixed degree defect in growing rank, the full degree range at the next staircase, and perturbations of a single gap.",
    "why": "Let δ=(n−1,…,0), N=binom(n,2), and η=λ−2δ+(n−1)·1. Expanding the given numerator from its highest t-degree gives [t^(N−d)]Pλ(x;−t)=Σ_S s_{η+Σ_{(i,j)∈S}(e_i−e_j)}, over d-element subsets of pairs i<j, with s interpreted by signed alternant straightening. At fixed d this needs only binom(N,d) subsets. The cancellation that matters is the subsequent sum of signed Kostka multiplicities at each monomial.",
    "compute": "1. For λ=2δ, start at d=4 and scan d≤5 for n=7 through 10, aggregating straightened shapes before computing monomial coefficients. 2. Independently scan every degree and every dominant monomial exponent for n=7, λ=2δ, using Hall–Littlewood branching. 3. At n=6,7 test λ=2δ+h(1^r,0^(n−r)) for 1≤r<n and h=1,2,3, starting at d=4. Use the supplied n=6 Schur coefficient as a calibration. For any negative monomial, retain (n,λ,α,k) and verify its integer coefficient by both methods."
  }
}
