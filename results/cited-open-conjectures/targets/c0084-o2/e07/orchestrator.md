{
  "action": "team",
  "reason": "Search unrestricted affine B₃ tops, extend the indefinite (2,4,6) triangle beyond length 14, and test full-flag affine C₃ with diagram 4–3–4. The first two already have zeros below positives; C₃ tests whether two double bonds can produce a failure outside the spherical intervals previously searched.",
  "hypothesis": {
    "idea": "A failure may occur outside the sampled top families, but for each top w it suffices to test sources x maximal in their W_{D_L(w)}–W_{D_R(w)} double cosets, where D_L and D_R are the left and right descent sets.",
    "why": "Suppose x fails lookup, ws<w, and xs>x. Right multiplication by s preserves I_w and defect. A positive z≥x gives a positive max(z,zs)≥xs by lifting. Any positive reflection neighbor y>xs would pull back to a positive reflection neighbor ys of x with ℓ(ys)≥ℓ(y)−1>ℓ(x). Thus xs also fails. The left-handed argument is identical; iterating these ascents reaches a double-coset maximum without losing the failure.",
    "compute": "In each type, enumerate tops by increasing length modulo inversion and diagram symmetry. Compute exact defects by reduced-word deletion, then propagate a positive-above flag downward along all covers. At each double-coset-maximal zero with that flag, inspect every upward reflection neighbor in I_w, not just maximal representatives or covers. Report the last fully exhausted length. For any survivor, independently rebuild I_w by subwords and give reduced x,w, a specific positive z≥x, and the complete neighbor-degree list."
  }
}
