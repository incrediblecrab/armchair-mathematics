{
  "action": "deepen",
  "reason": "The standard S₃ sector is settled at N=15,18, but the sign and trivial sectors are not. A column-weight test can distinguish blocks where equality is automatic from those where a rank jump is still possible.",
  "hypothesis": {
    "idea": "In G(3,5) with ordered residues (0,0,0,1,2), a classical harmonic in an untested S₃ sector may require cancellation between different values of the squared column-weight sum, and that cancellation may fail to lift.",
    "why": "Let u be the five output column totals for an operator of order d. A contributing source has totals u+d e_j. On the source shell s=Σᵢ(u+d e_j)ᵢ², the deformation coefficient is 1+q u_j, where u_j=(s−Σᵢuᵢ²−d²)/(2d). Thus each output row restricted to one shell is just rescaled. Every classical kernel vector supported on one shell is already formally harmonic, and both S₃ projectors preserve the shells.",
    "compute": "Budget 32 sandbox runs. Reuse the N=15,18 shape matrices with 3–5 parts, projecting to sign and trivial S₃. Stack all positive orders divisible by 3. For each classical matrix A compute δ=nullity(A)−Σ_s nullity(A restricted to shell s). Skip blocks certified to have δ=0; test the others in increasing matrix size. Screen at q=1,2 modulo 65537. For any apparent jump, certify the exact classical rank R by a pivot minor and independent rational kernel vectors, then report a nonzero (R+1)-minor at rational q with basis order, indices, and determinant residue. For ties, apply the exact lift test to a complement of the shell-supported kernels; sampled ties alone do not certify equality."
  }
}
