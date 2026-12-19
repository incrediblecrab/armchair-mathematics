{
  "action": "deepen",
  "reason": "A proof for regular invariant triangulations would rule out that entire class in every dimension. The key is to average the lifting before restricting to a link: the box stabilizer need not fix the chosen interior coface.",
  "hypothesis": {
    "idea": "For a regular invariant triangulation, every box summand in equation (15) contains a trivial representation in every degree in which that summand is nonzero.",
    "why": "Let F support a box point, H be its stabilizer, and C be an interior coface of F of minimum cardinality, counting vertices. Set e = d+1−|C|. The reduced star ring of F should have last nonzero degree e, exactly the dimension of the complete fan transverse to C. An H-invariant lifting class whose restriction has nonzero e-th power then supplies invariants in all degrees 0 through e.",
    "compute": "Prove the degree formula by canonical-module reciprocity: the interior faces of star(F) are exactly the interior cofaces containing F. Average a strictly convex lifting over H, then restrict its class along the reduced star-ring map from F to C. After subtracting a linear function on the homogenized span of C, verify that the restriction is strictly convex on the transverse fan, so its e-th power has positive degree by the volume formula (use the unit for e=0). This detects every lower power without requiring the restriction map to be H-equivariant. Apply the box-height shift and Frobenius reciprocity, including the zero box."
  }
}
