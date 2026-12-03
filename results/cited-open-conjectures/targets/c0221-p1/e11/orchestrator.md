{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. One untested family has both an explicit classical harmonic to try to lift and a small exact matrix: take two alternating singleton rows in the column-sign component of S_n. The earlier alternating-mark results assumed positive residues; for S_n every residue is zero.",
  "hypothesis": {
    "idea": "Let Δ be the Vandermonde in x, N=n(n−1)/2, and P(u,k)=Σ_j u_j ∂_{x_j}^k. Test whether H=(P(y,2)P(z,3)−P(z,2)P(y,3))Δ lifts in multidegree (N−5,1,1).",
    "why": "Commuting a classical power-sum derivative past P(u,k) produces another power-sum derivative, so H is classically harmonic. It is nonzero: the two marked columns can both finish with x-exponent n−4, leaving exponents 0,…,n−3 on the unmarked columns. The q-dependent residual weights invalidate the classical commutator argument, but that alone is not a rank gap.",
    "compute": "Test n=6,…,10. Use signed orbit sums of y₁z₂ x₁^a x₂^b ∏_{j=3}^n x_j^{c_j}, alternating in columns and under y↔z, with a≤b and c₃<⋯<c_n. Form the full pencil A+qC using every positive deletion fitting the multidegree. First seek an exact left-null vector w with wᵀA=0 and wᵀCH≠0: this certifies that H cannot lift even to first order, hence formal nullity drops. If that test ties, check the whole block by the pivot-lift test; certify any rank jump with the exact classical rank and a larger minor nonzero at an integer q modulo a prime."
  }
}
