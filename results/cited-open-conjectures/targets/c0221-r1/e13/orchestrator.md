{
  "action": "deepen",
  "reason": "The exact evidence favors equality. But the fifth-column calculation at total degree 16 tested only two-row representations. Three-row representations in the same block are a distinct test: all five residues are low, and a zero-residue column can still constrain light exponents after one level increase.",
  "hypothesis": {
    "idea": "Test whether a classical harmonic is lost in a three-row representation of G(3,5), with ℓ=3, ordered residues ρ=(0,0,1,2,1), total degree 16, and odd sign under (12).",
    "why": "Taking only GL₃ highest weights λ with exactly three parts excludes every representation covered by the two-set calculation. The total level is (16−Σρ)/3=4, so all feasible operator orders fit in one finite calculation.",
    "compute": "For each such λ, split by (35) sign and form the legal transpose matrix directly. For k=1,…,4, enumerate source levels Σu_j=4−k and all slots |d|=3k; raising column j has coefficient 1+q(ρ_j+3u_j). Compare ranks at q=0 and q=1,7 modulo 65537, skipping blocks of full classical target rank. For any apparent gain, certify the classical rank r over ℚ and exhibit a nonzero specialized (r+1)-minor. That certifies loss at formal q; matching sampled ranks do not certify equality."
  }
}
