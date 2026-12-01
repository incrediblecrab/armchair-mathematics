{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (unnumbered): “The finite version of Fuglede’s conjecture asks whether tiling and spectrality are equivalent.”",
  "reason": "The extraction gives the standard finite-abelian formulation of the §1 equivalence; the 12-point witness in dimension ten does not address Question 10.2, “Does every 64-point spectral subset of 𝔽₂⁹ tile?” The eleven nonzero frequencies are the low ten bits of the cyclic shifts of S = {0,1,2,4,5,7} modulo 11. Each shift by 1 through 5 meets S in three positions (for shift 1, they are {1,2,5}); by symmetry this covers all nonzero shifts, so every pair of distinct frequencies differs in w = 5 or 6 bits after truncation. On the listed 12 points the character inner product is 11 − 2w + (−1)^w = 0, giving an orthogonal basis, whereas a translation tiling is impossible because 12 does not divide 1024. The refuted implication is already known to fail: §1 states, “For context, Ferguson and Sothanaphan [4] studied the finite-field conjecture and established, among other results, a counterexample in 𝔽₂¹⁰.”",
  "check_next": "A direct check should find weight 5 for 36 of the 66 pairwise frequency XORs and weight 6 for the other 30. Compare with [4] before claiming these particular coordinates, rather than the dimension-ten failure, were already published."
}
