{
  "action": "team",
  "reason": "Three parallel tests cover every untested multilinear S₅ type. For H=S₃×S₂ acting on column labels, Pieri’s rule gives the S₅ types detected by each H-character: (++): (5),(4,1),(3,2); (−+): (3,1,1),(2,1,1,1); (−−): (2,2,1),(2,1,1,1),(1⁵). A rank jump in any one test suffices; the other H-components cannot compensate.",
  "hypothesis": {
    "idea": "A classical harmonic in a non-sign S₅ type fails to deform in multidegree (1⁶) or (1⁷). Test one H-character per worker, starting with six rows.",
    "why": "Signed H-orbit sums give explicit bases for all three tests without constructing S₅ Specht matrices. The earlier sign calculation tested only type (1⁵).",
    "compute": "Index monomials by colorings f:[s]→[5]. Stack every nonempty row subset T: it contributes only if f is constant on T, say with color j, and then outputs f restricted to [s]\\T with coefficient 1+q(|f⁻¹(j)|−|T|). Restrict to the chosen signed orbit sums, discarding orbits whose stabilizer has nontrivial character. Screen ranks at q=0,1,2 modulo 101. For any apparent jump, certify the exact classical rank r over ℚ and exhibit row and column indices for an (r+1)-minor nonzero modulo 101 at the tested integer q. Its determinant is then a nonzero polynomial, proving a jump for formal q. A modular tie is not an equality certificate."
  }
}
