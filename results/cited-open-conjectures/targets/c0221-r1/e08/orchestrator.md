{
  "action": "deepen",
  "reason": "The exterior calculation tests hook-shaped row representations. A tableau calculation can test every row shape in a mixed-residue block without enumerating monomials separately for each number of rows.",
  "hypothesis": {
    "idea": "Test whether a non-hook row representation loses a harmonic in G(4,4) (m=n=4), with ordered column residues (0,1,2,3) and total degree 6+4t for t=2,3,4. Prioritize shapes with third part at least two, then finish the census.",
    "why": "The four distinct residues give different deformation coefficients with no column-swap symmetry to force cancellation. At t=2 the order-eight slot first appears; t=3,4 test interactions with higher slots. A rank increase in one row highest-weight space suffices, since specialization prevents a compensating rank decrease elsewhere.",
    "compute": "For each partition λ of 6+4t of length at most four, use the semistandard flag-minor basis of row highest-weight polynomials. For slot k=1,…,t take source tableaux on five column labels of content (b₁,…,b₄,4k), where b=r+4v and |v|=t−k. Map each basis polynomial F(X,y) to Σⱼ(1+qbⱼ)F(X,xⱼ), straighten in the four-label target basis, and concatenate the slots. This substitution implements the transpose directly. Screen ranks at q=0,1,2 modulo 65537. For any apparent increase, certify the classical rank R over Q and exhibit a nonzero (R+1)-minor at an integer q modulo the prime. That certifies loss for formal q at multidegree λ; matching sampled ranks do not certify equality."
  }
}
