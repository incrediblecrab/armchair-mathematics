{
  "action": "team",
  "reason": "A power of q only shifts exponents, so one negative Laurent coefficient suffices. Start with an exact small-degree search, then use two cheaper tests to reach larger shapes.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: all small partitions, larger partitions at the Jack limit q=1, and shapes whose integral prefactor vanishes at t=q^{-m}.",
    "why": "The Jack limit can certify failure with a single negative rational number. Vanishing prefactors merit a separate test: P_mu can have a pole there, so substituting into the prefactor alone can incorrectly discard a nonzero Schur coefficient.",
    "compute": "1. For |mu| <= 9 and 1 <= m <= 10, form J_mu at generic q,t by monic Macdonald orthogonalization and (1.1), cancel each Schur coefficient, then substitute t=q^{-m} and divide by (q-1)^|mu|. Scan every Laurent coefficient for negativity. 2. In larger degrees, test the exact q=1 limit m^|mu| J_mu^(-1/m) in the Schur basis, specializing the integral Jack polynomial only after cancellation. 3. For m=1,2, prioritize larger shapes with arm(c)=m(leg(c)+1); evaluate the canceled normalized Schur coefficients exactly at q=2. Verify any hit from (1.1) and record mu, m, the Schur index, and the exact negative coefficient or value."
  }
}
