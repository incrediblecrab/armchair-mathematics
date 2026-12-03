{
  "action": "extremes",
  "reason": "The bounded partition search and single-terminal-gap tests leave a distinct regime open: high-rank minors with two long blocks of adjacent columns, both shifted far from zero. Within each block the factorial moment columns become nearly proportional after scaling, so determinant cancellation is strong. The evidence still favors positivity; cancellation is a reason to test this family, not a certificate.",
  "hypothesis": {
    "idea": "Use rows I=(0,…,r−1) and columns J=(s,…,s+u−1,s+u+g,…,s+r−1+g). Take u near r/2 so the gap moves an entire block rather than one terminal column.",
    "why": "The partition excess is rs+(r−u)g, well beyond 24 even at moderate rank. Varying g while keeping r,s,u fixed separates the effect of an interior gap from that of a large common shift; g=0 gives the solid-minor control.",
    "compute": "Start with r=16,32,48, u=floor(r/2), s in {r,4r}, and g in {0,1,r,4r}. Screen both edge and interior degrees by reducing the defining determinant modulo t^L−q for positive rational q: residue j is exactly the weighted sum Σ_h q^h [t^(j+hL)]M. Use q=1 and q<1 to probe the center and lower tail. If a residue is negative, double L with the modulus changed to t^(2L)−q²; at least one of the two child residues must remain negative. Continue until a single degree is isolated, then independently recompute that coefficient from the defining products. Positive grouped sums alone do not exclude a counterexample."
  }
}
