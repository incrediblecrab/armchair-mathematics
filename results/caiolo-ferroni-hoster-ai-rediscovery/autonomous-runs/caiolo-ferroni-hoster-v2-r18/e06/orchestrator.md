{
  "action": "deepen",
  "reason": "Test a matroid construction in which dense projective flats survive but every newly created flat has a Boolean lower interval. Unlike a formal mixture, the relative contributions can be tuned by integer multiplicities, and the actual flag counts remain tractable.",
  "hypothesis": {
    "idea": "In PG(d−1,q), mark the circuit consisting of the d coordinate points and their sum. Replace each marked point by m parallel copies and every other point by n copies, obtaining N. Take the k-fold elongation M, with rank function r_M(X)=min(|X|,r_N(X)+k). Search both m≫n and n≫m.",
    "why": "The flats split exactly into subsets X with |X|−r_N(X)<k and old projective flats with nullity at least k. The first class has Boolean lower intervals. The second contains flags of both kinds. Concentrating copies on the circuit changes the Boolean flag counts without removing any projective flats; varying k changes the ranks at which the two contributions meet.",
    "compute": "Start with d+k=6, then sweep ranks 7–16 with |E|≥d+k. Compress each old flat by its dimension and number of marked points: in every proper flat the marked points are independent. For each old subspace U, Gaussian-lattice Möbius inversion of binom(|E_U|,j) counts j-subsets with old span exactly U. Use those with j−dim(U)<k as Boolean intervals and count the remaining old flats once each. Apply the incidence inversion from the definitions. Test the exact gamma discriminant in rank six and use squarefree factorization with Sturm counts in higher ranks. For any failure, report (d,q,k,m,n), the polynomial, and its exact root-count certificate."
  }
}
