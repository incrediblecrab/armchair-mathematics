{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (unnumbered): “The finite version of Fuglede’s conjecture asks whether tiling and spectrality are equivalent.”",
  "reason": "The extraction gives the standard finite-abelian reading of §1; in the binary setting its tests match “exactly one representation” (Definition 2.1) and “an orthogonal basis of this function space” (Definition 5.4). On the ten unit vectors and the all-ones vector, the negative signs of the eleven nonconstant characters occupy the cyclic shifts of {0,1,2,4,5,7} modulo 11: evaluation at 1023 appends the parity bit to each mask. Every nonzero shift overlaps that support in three positions (shift 1 gives {1,2,5}), so every pair of distinct columns, including pairs with the constant column, differs in six signs and has inner product 12−2·6=0. The 12-point set is therefore spectral but cannot tile, since 12 does not divide 1024. Section 1 already credits Ferguson and Sothanaphan [4] with “a counterexample in F₂¹⁰”, so failure of the equivalence in this group is known. The witness meets neither the size nor the dimension in Question 10.2: “Does every 64-point spectral subset of F₂⁹ tile?”",
  "check_next": "Compare the domain and spectrum with [4] up to affine coordinate changes before claiming they are the same witness; the §1 citation establishes the dimension-ten failure, not the identity of the masks."
}
