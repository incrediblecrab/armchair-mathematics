{
  "action": "synth",
  "reason": "The quickest decisive test is to revisit the 24 hyperbolic and 368 affine Ã₃ pairs with the largest admissible parabolic. Enlarging J can disqualify the sole defective neighbor without changing any degree. The same test can then exhaust F₄, which has only 1,152 elements and no reported exhaustive result.",
  "hypothesis": {
    "idea": "A zero-defect start may lie below a defective point even though every defective reflection neighbor loses at least one right descent shared by the start and the top.",
    "why": "For fixed x,w, take K = D_R(x) ∩ D_R(w). If a defective neighbor belongs to M_K, it works for every admissible J. If none belongs to M_K and there is a defective point above x, then J = K gives a counterexample.",
    "compute": "For each top w, form P = {z ≤ w : d_w(z) > ℓ(w)} and its downward Bruhat closure. For each x in that closure but outside P, test whether any y in P satisfies x < y, yx⁻¹ ∈ T, and K ⊆ D_R(y). Run this first on the saved pairs with K strictly larger than the tested J, then on every F₄ top and start. For any failure, give reduced words for x,z,w with x ≤ z ≤ w, and independently enumerate all reflections to certify the degrees at z, x, and every eligible upward neighbor, including noncovers."
  }
}
