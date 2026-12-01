{
  "faithful": false,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Definition 12.3 (Slice degeneration, residual and liftable plinth). “Let D be triangular with local slice s, D(s) = 1, whose denominators vanish along a boundary divisor V(π). Write δπ for the residual derivation on Ā = A/πA and K̄ = Aᴰ/πAᴰ for the residual kernel. Slice degeneration is the phenomenon ker δπ ⊋ K̄: the residual derivation acquires new invariant coordinates invisible generically. The residual plinth is K̄ ∩ δπ(Ā); the liftable residual plinth is Lπ := im(pD → K̄), pD = Aᴰ ∩ D(A), the classes that actually lift to global plinth elements. In general Lπ ⊆ K̄ ∩ δπ(Ā), with equality an open question at each divisor.”",
  "reason": "The extraction allows any characteristic-zero domain, whereas Remark 2.4 says “Every result is over a field of characteristic zero”; this difference is harmless for the witness over ℚ. On ℚ[x,y,z], the rules D(x)=0, D(y)=x² and D(z)=y² give a triangular locally nilpotent derivation, x is an invariant prime, and D(y/x²)=1. Cancellation in D(xh)=xD(h) gives R∩xA=xR, so R/xR is exactly the image used by the checker; degeneration also occurs, since δ(y)=0 but homogeneity and R₁=ℚx rule out an invariant lift of y. The invariant F=y³−3x²z reduces to y³=δ(yz), placing y³ in the residual plinth. For every polynomial g, the coefficient of x²y² in D²g is four times the coefficient of y³ in Dg modulo x, so no g with D²g=0 can give a plinth lift of y³. This answers the general equality question negatively; Remark 12.5 records a different class, saying “this class is liftable: it is f̄₁₃ for the global plinth element of Theorem 11.2.”",
  "check_next": "Check the coefficient identity on the six quadratic monomials: only yz contributes to either coefficient, with D(yz)=x²z+y³ and D²(yz)=4x²y². Since D raises total degree by one, no term of another degree can cancel the obstruction."
}
