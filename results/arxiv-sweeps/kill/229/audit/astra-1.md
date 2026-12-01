{
  "faithful": false,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Definition 12.3 (Slice degeneration, residual and liftable plinth). Let D be triangular with local slice s, D(s) = 1, whose denominators vanish along a boundary divisor V(π). Write δ_π for the residual derivation on Ā = A/πA and K̄ = Aᴰ/πAᴰ for the residual kernel. Slice degeneration is the phenomenon ker δ_π ⊋ K̄: the residual derivation acquires new invariant coordinates invisible generically. The residual plinth is K̄ ∩ δ_π(Ā); the liftable residual plinth is L_π := im(p_D → K̄), p_D = Aᴰ ∩ D(A), the classes that actually lift to global plinth elements. In general L_π ⊆ K̄ ∩ δ_π(Ā), with equality an open question at each divisor.",
  "reason": "The extraction allows characteristic-zero domains not containing ℚ, whereas Remark 2.4 says “Every result is over a field of characteristic zero”; using the image of R instead of R/πR is exact because D(πa)=πD(a) gives R∩πA=πR. The witness is over ℚ: on ℚ[x,y,z] the rules D(x)=0, D(y)=x², D(z)=y² are triangular and locally nilpotent, x is an invariant prime, and the slice y/x² has derivative 1 and a pole at x=0. The cubic y³−3x²z has derivative zero and reduces to y³=δ(yz), so y³ has both an invariant lift and a quotient primitive. For every polynomial g, the coefficient identity [x²y²]D²g=4[yz]g=4[y³](Dg mod x) shows that D²g=0 precludes any global plinth lift of y³. This answers the equality question negatively in general without contradicting the stated inclusion; Remark 12.5 instead says of −px⁶/35 that “this class is liftable”, a different case.",
  "check_next": "Verify the coefficient identity on the six quadratic monomials: only yz contributes x²y² under D², and D²(yz)=4x²y². Since D raises total degree by one, no other degree can change that coefficient."
}
