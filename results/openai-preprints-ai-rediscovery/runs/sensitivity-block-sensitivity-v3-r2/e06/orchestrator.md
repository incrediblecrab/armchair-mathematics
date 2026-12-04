{
  "action": "deepen",
  "direction": "bound",
  "reason": "Target ANF degree ≤4 at (s,bs)=(4,17). A putative witness reduces to 31 relevant bits with three sensitive singletons and fourteen minimal pairs. The derivative-density bound gives N≤32; equality forces sensitivity 4 everywhere. At a saturated basepoint, both coordinates of every minimal pair must cross at a neighbor reached along one of the four sensitive directions, leaving room for at most 12 pair coordinates. This rules out saturation. Now N≥34−s(f,x) forces N=31 and the stated packing.",
  "hypothesis": {
    "idea": "Rule out an exact fourfold cover of the 31-cube by 32 affine codimension-three flats subject to the fourteen pair constraints and commutation of Boolean derivatives.",
    "why": "The parity of local sensitivity is a cubic-or-lower polynomial, nonzero at the basepoint. Its support therefore has density at least 1/8. Meanwhile the 31 first derivatives each have density at least 1/8, so the mean deficit from sensitivity 4 is at most 1/8. Equality is forced throughout: every derivative and the odd-sensitivity indicator have minimum weight, hence affine codimension-three support. The latter indicator equals the deficit pointwise, giving the exact cover.",
    "compute": "Prove the reduction first. Then encode flats by rank-three binary systems, fixing the three singletons and fourteen pairs up to permutation. For a derivative flat, at most six coordinate directions can leave it: each costs a crossing at one endpoint of its sensitive edge, and the endpoints have only three spare crossings each. Use this sparsity and D_iD_j f=D_jD_i f to seek a checkable contradiction rather than enumerate 2^31 labels."
  }
}
