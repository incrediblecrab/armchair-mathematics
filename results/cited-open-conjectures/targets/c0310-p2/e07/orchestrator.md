{
  "action": "deepen",
  "reason": "The evidence favors positivity. The quartic is the first unresolved coefficient, and its new negative three-step term can be summed exactly across columns before estimating it.",
  "hypothesis": {
    "idea": "Every consecutive-row minor of degree D≥8 has positive [t⁴]. Test this by grouping equal total shifts, rather than bounding signed Vandermondes separately.",
    "why": "Put N_i=j_i+1 and Q(z)=∏_i(z−N_i). Relative to the constant determinant, the single three-step contribution is exactly −(1/6)[z^(−1)] u(z)Q(z+3)/Q(z), expanded at infinity, with u(z)=z(z−1)(z+4)/12. Indeed, the normalized one-jump recurrence gives u(n+1)=(1+3/n)u(n)+1, u(1)=0; taking residues then sums all shifted Vandermondes, including crossings.",
    "compute": "Combine that residue with the mixed one- and two-step terms in the quartic expansion, retaining collision derivatives. Test the grouped bound against exact quartics, then use highest-path growth to bound the range of max N_i where it is inconclusive. In that range compute [t⁴] directly from the defining products modulo t⁵. Only a negative coefficient of the full determinant counts, not a negative grouped bound."
  }
}
