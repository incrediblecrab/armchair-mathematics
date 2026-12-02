{
  "action": "extremes",
  "reason": "The earlier interval bundles used a fixed base. Iterated lifts can feed the asymmetry of one stage into the next, and there is an exact shortcut: for any fixed base, each final γ coefficient is minimized by collapsing the new interval over a single facet.",
  "hypothesis": {
    "idea": "Start with Q₀={0} and iterate Q′={(x,y): x∈Q, −1≤y≤1+a·x}, with −a∈2Q∨. Test whether mixed intermediate slopes followed by an extremal final slope give a negative higher γ coefficient.",
    "why": "The admissibility condition makes every interval nonempty. Integral affine endpoints preserve lattice vertices, and the facet inequalities retain right-hand side one with the origin strictly interior, so Q′ is reflexive. A coherent staircase triangulation of the columns over each simplex of a quadratic base triangulation gives the triangulation certificate. Crucially, L_Q′(k)=(2k+1)L_Q(k)+a·Σ_{x∈kQ∩ℤᵈ}x. Thus each γ_i(Q′) is affine in a, and its minimum over all admissible lattice slopes is attained at a=−2u for a facet normal u of Q.",
    "compute": "Search in increasing dimension from 4. For intermediate lifts include mixed slopes a=−u−v from distinct facet normals, especially when successive roofs depend on overlapping coordinates. For the final lift test only a=−2u: this loses no possible negative for that base. Compute counts and first moments by exact nested power sums through k=⌊dim(Q′)/2⌋, then recover every γ_i by binomial inversion. For a hit, retain the slope matrix, full Ehrhart numerator, coherent lifting, unit determinants and flag check."
  }
}
