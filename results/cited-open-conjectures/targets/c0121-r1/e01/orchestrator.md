{
  "action": "team",
  "reason": "Every cluster monomial is log-concave and unimodal in its own cluster: each nonzero slice is a singleton. Thus one bad slice in any other seed settles the corresponding independence question.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: exhaustive low-degree monomials in ranks 4 and 5; powers and mixed powers of compatible diagonals crossing many initial diagonals; and odd-rank seeds where distinct expansion terms can merge because the exchange matrix has a kernel.",
    "why": "The first search gives a baseline without assuming a seed shape. The other two target coefficient multiplicities that a search on individual cluster variables could miss.",
    "compute": "Use polygon triangulations with boundary edges set to 1 and exact Ptolemy expansions. In the exhaustive track, enumerate initial triangulations up to dihedral symmetry and all noncrossing diagonal multisets of total degree at most 4. Group Laurent coefficients by all exponents except one, filling missing integer positions with zeros. Test the two properties separately. Retain the labeled triangulation, diagonal multiset, direction, fixed exponents, and exact failing coefficients so any hit can be independently verified."
  }
}
