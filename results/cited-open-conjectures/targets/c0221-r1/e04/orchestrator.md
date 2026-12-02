{
  "action": "team",
  "reason": "A diagonal basis change makes every order-m equation exactly classical, so the search can focus on whether higher orders cut the classical kernel further. Three parallel tests can distinguish the effects of adding a third residue, a fourth residue, or a third variable set.",
  "hypothesis": {
    "idea": "Test G(3,4) with residues (0,0,1,2) in two sets at (6,6) and in three sets at (4,4,4); independently test G(4,4) with residues (0,1,2,3) in two sets at (9,9). Each block has total degree three m-steps above its minimum, so only orders m, 2m, and 3m can act.",
    "why": "In divided powers, rescale each basis vector by the reciprocal product of 1+q(r_j+mh) over columns j and 0≤h<(|A_j|−r_j)/m. In the rescaled bases every order-m lowering coefficient is 1. An order-2m lowering into column total b instead has coefficient 1/(1+q(b+m)), which distinguishes the residues.",
    "compute": "Compute the fixed order-m kernel exactly and restrict the stacked order-2m and order-3m maps to it. Split by the equal-residue swap where available. For each block, establish the exact restricted rank r at zero, then seek a nonzero (r+1)-minor at q=1 modulo 65537. Retain the basis convention, minor indices, and determinant residue for any hit; matching sampled ranks alone do not close a block."
  }
}
