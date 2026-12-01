{
  "faithful": false,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Definition 12.3 (Slice degeneration, residual and liftable plinth). Let D be triangular with local slice s, D(s) = 1, whose denominators vanish along a boundary divisor V(π). Write δ_π for the residual derivation on Ā = A/πA and K̄ = A^D/πA^D for the residual kernel. Slice degeneration is the phenomenon ker δ_π ⊋ K̄: the residual derivation acquires new invariant coordinates invisible generically. The residual plinth is K̄ ∩ δ_π(Ā); the liftable residual plinth is L_π := im(p_D → K̄), p_D = A^D ∩ D(A), the classes that actually lift to global plinth elements. In general L_π ⊆ K̄ ∩ δ_π(Ā), with equality an open question at each divisor.",
  "reason": "The extraction allows characteristic-zero domains not containing a field, whereas Remark 2.4 says “Every result is over a field of characteristic zero”; using the image instead of the quotient is equivalent because R ∩ πA = πR for nonzero invariant π in a domain. The witness is over ℚ: on ℚ[x,y,z] the rules D(x)=0, D(y)=x², D(z)=y² are triangular and locally nilpotent, and the slice y/x² has derivative 1 and a pole along the invariant prime x. The invariant y³−3x²z reduces to y³=δ(yz), so y³ belongs to the residual plinth. The kernel also grows strictly: δ(y)=0, but any lift of y has linear part y+cx, whose derivative x² cannot be canceled by higher-degree terms. For every polynomial g, the coefficient identity [x²y²]D²g = 4[yz]g = 4[y³](Dg mod x) rules out a global plinth lift, which would require D²g=0 and Dg mod x=y³. This disproves universal equality, not the inclusion or the distinct positive example in Remark 12.5: “So 0 ≠ −px⁶/35 ∈ L_q.”",
  "check_next": "Verify the obstruction on the six quadratic monomials: D²(yz)=4x²y², and none of the other five contributes x²y². Since D raises total degree by one, no other degree of a putative primitive can change that coefficient."
}
