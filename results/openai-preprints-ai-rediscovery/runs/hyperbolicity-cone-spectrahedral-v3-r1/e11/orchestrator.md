{
  "action": "team",
  "reason": "Test both directions on the four-variable cyclic Choi map. Unlike the three-variable example with a reported pencil, this map has intersecting projective lines of zeros. Those intersections give constraints on arbitrary pencils, while cyclic and sign symmetry make an exact positive construction tractable.",
  "direction": null,
  "hypothesis": {
    "idea": "Use Q(x) = diag(3x_i² + x_{i+1}²) − xxᵀ, with indices modulo four. At x = e_i its kernel is the plane y_i = y_{i−1} = 0. A threshold witness must therefore satisfy V(e_i)(u⊗y) = 0 for every u⊗y in W over that entire plane, not just for an attaining vector.",
    "why": "At a coordinate axis two zero planes meet. The corresponding vanishing identities constrain different coefficient maps on the same fibre. This tests compatibility that separate pointwise rank calculations miss. Fibre dimensions can jump at the intersection, so a generic kernel basis must not be specialized there without proof.",
    "compute": "1. Prove Q is PSD and formalize the threshold candidate and its zero-plane identities. 2. On the negative branch, apply those identities to the polynomial kernel module defined by u⊗y ∈ W on each plane; track which sections extend to their intersection and test the resulting constraints against attainment. Require any contradiction to hold for arbitrary auxiliary dimension. 3. On the positive branch, search for an exact Gram factor of the symmetric-power compression, splitting by sign characters and cyclic symmetry. Certify a successful factor by rational arithmetic; failure at a fixed degree does not obstruct larger pencils."
  }
}
