{
  "action": "deepen",
  "reason": "Test whether the red count is invariant separately on each symmetrizer level. This would explain the constant fixed-vertex subtotal in the diagonal fold and address ranks beyond the enumeration.",
  "hypothesis": {
    "idea": "Work in independent tropical Y-coordinates before restricting to gaps arising from T-labelings. Across a generic chamber facet, all mutations that change color should have the same symmetrizer value. The weighted cluster dilogarithm identity would then force their unweighted net change in red count to be zero.",
    "why": "Let D=diag(d_i) symmetrize B. On a strict chamber, write the current log-Y forms as columns of C. For each tropical mutation matrix E, both E and D E D^{-1} are integral unimodular: the off-diagonal entries use d_k b_ki/d_i=-b_ik. Thus each column c_i is primitive and gcd(D c_i)=d_i. All forms vanishing on one facet have the same primitive normal up to sign, so their d_i agree.",
    "compute": "First verify that the designated belt is a seed period for independent Y-variables, not merely periodic on the T-gap image, and match the dilogarithm sign to red. Then evaluate the common count on a reference orbit: in the staggered gap recurrence take z_k(t)=v_k a_t for a common positive Perron vector of Γᵀ and Δᵀ, with a_{-1}=-1 and a_0=1. Use the scalar recurrence to check for hΓ strictly positive half-steps followed by hΔ strictly negative ones. Count active vertices over 2(hΓ+hΔ) half-steps, explicitly handling parity when both Coxeter numbers are odd."
  }
}
