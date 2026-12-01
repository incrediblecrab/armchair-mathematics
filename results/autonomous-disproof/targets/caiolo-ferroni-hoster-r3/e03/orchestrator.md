{
  "action": "deepen",
  "reason": "The closest known approach to failure occurs in a disconnected rank-9 family. Adding a line that joins its two components makes the matroid connected while preserving enough symmetry to test arbitrarily large parameters rather than just small flat lattices.",
  "hypothesis": {
    "idea": "Start with N = U(2,m+1) ⊕ PG(6,q), choose one point a and b from the respective summands, and add t distinct new points on the line ab. Test whether this perturbation sends any of the four Chow roots approaching −1 off the real axis.",
    "why": "The gamma quartic is an affine pencil G_t = G_0 + t(G_1−G_0). Indeed, flats spanned by old points form a copy of L(N). Every other flat contains exactly one new point: two would span ab, making the flat old-spanned. A flag using such flats therefore uses a single new-point label throughout them. This reduces the whole t-search to two exact quartics for each (m,q).",
    "compute": "For old S and new D use r(S∪D)=r_N(S)+min(|D|,2−|{a,b}∩cl_N(S)|). Compute G_0 and G_1 by the triangular incidence recurrence, grouping projective flats by dimension and incidence with b. For each (m,q), isolate the nonnegative real zeros in t of the pencil’s discriminant and leading coefficient; test an integer in each resulting interval and every integral boundary by square-free Sturm count. Prioritize large q and varying m, where the unperturbed Chow roots crowd −1. Recompute any failure directly via AH*=T at the explicit integer triple."
  }
}
