{
  "action": "deepen",
  "reason": "Adding a zero-residue column to the tested G(3,4) sector gives an S₃ symmetry on the three zero-residue columns. At total degrees 15 and 18, the four-column classical kernel has no partition of length at least three. Thus a classical harmonic of such a shape in the new sector cannot come from simply leaving one zero-residue column unused.",
  "hypothesis": {
    "idea": "Test G(3,5), ordered residues (0,0,0,1,2), in the standard S₃ representation at total degrees 15 and 18. Look for a classical harmonic of shape λ with at least three parts that fails to lift.",
    "why": "This retains the three distinct residues and the degrees already understood, while testing a symmetry type unavailable for the previous pair of interchangeable columns.",
    "compute": "In the six-column auxiliary-variable construction, project the source by P=(1+(12))(2·id−(123)−(132))/6, which selects one line per standard S₃ copy. For each partition λ of 15, then 18, with three to five parts, stack orders 3,6,…,|λ|. Skip blocks certified full-column-rank at zero. For each remaining block compute the exact classical rank R and screen at q=1,2 modulo 65537. A rank above R gives a counterexample: save the ordered basis, row and column indices, and nonzero determinant residue of an (R+1)-minor, together with the exact classical rank certificate. Treat tied specialization ranks as inconclusive."
  }
}
