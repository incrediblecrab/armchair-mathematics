{
  "action": "deepen",
  "reason": "The projective deletion result rules out changing only the atoms. A quadratic form gives explicit restrictions where entire lines and higher flats disappear together, yet exact flag counting remains practical in high rank.",
  "hypothesis": {
    "idea": "Take a nondegenerate quadratic form Q on F_q^n for odd q. Partition projective points by whether Q is zero, a nonzero square, or a nonsquare; retain any nonempty proper union of these classes. Test the resulting linear matroids and their truncations.",
    "why": "The class is independent of the projective representative. Retaining only zeros gives both two-point secants and full isotropic lines; retaining only squares removes every totally isotropic flat. These choices test different patterns of missing flats beyond the rank-3 conic bases already examined.",
    "compute": "Start with n=5 through 18, q=3,5,7,9,11 and both determinant classes. Group ambient subspaces by dimension, radical dimension and determinant class of the nonsingular quotient. Count retained points and hyperplanes by type. A subspace is spanned exactly when no hyperplane contains all its retained points. Before filtering to spanned types, multiply adjacent containment matrices and divide by the number of complete flags in the rank-gap quotient to obtain all interval counts. Use these counts for exact gamma and Sturm tests. For any failure, specify Q, the retained classes and truncation rank, then independently invert the defining kernel and certify the root-count deficit for H* itself."
  }
}
