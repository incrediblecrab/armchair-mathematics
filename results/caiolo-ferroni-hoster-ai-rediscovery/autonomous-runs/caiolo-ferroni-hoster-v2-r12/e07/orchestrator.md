{
  "action": "deepen",
  "reason": "The ordered free products stayed well separated. Quadrics offer a different way to vary flag counts: two singular points span either a line with exactly two retained points or a line with all q+1 points. Both occur in the same matroid.",
  "hypothesis": {
    "idea": "Test rank-k truncations of the vector matroid on the singular projective points of a nondegenerate quadratic form over F_q. A failure may occur as k passes the Witt index, the maximum dimension of a totally singular subspace.",
    "why": "Varying k across that index changes which proper flats can be totally singular. Unlike an arbitrary point restriction, this family admits an exact incidence computation by quadratic-form type, without enumerating its points.",
    "compute": "Use q=3,5,7,11, both determinant square classes, ambient dimensions n=7,...,24, and 5≤k≤n. Group subspaces by dimension, radical dimension, and determinant class of the nondegenerate quotient. Keep a subspace exactly when that quotient is zero or isotropic: then its singular vectors span it. To count subspaces inside a flat with radical dimension h, choose their j-dimensional intersection with the radical and their projection X to the quotient; each pair has q^((h−j)dim X) lifts. Count X by choosing its totally singular radical T and a nondegenerate subspace of T-perp/T using orthogonal-group orders. Retain ranks below k and adjoin the truncation top. Compute H* by the logged C recurrence and use exact Sturm counts on square-free Q, treating zero separately. For any deficit, report the form, q, n, k, and verify Q independently from flag counts."
  }
}
