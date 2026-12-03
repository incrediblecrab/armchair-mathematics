{
  "action": "deepen",
  "reason": "A single critical point rules out every completion of a fixed F, regardless of degree: a polynomial automorphism has invertible Jacobian everywhere. Search for that obstruction together with an explicit quotient isomorphism, rather than testing candidate completions.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Seek an embedding of the affine plane in three-space whose defining polynomial F has a critical point off its zero fiber. Translation and scalar rescaling let us prescribe F(0)=1 and ∇F(0)=0 without losing any such example.",
    "why": "Write X=(x,y,z). Seek polynomial maps a(s,t) and b(X) satisfying F(a)=0, b(a)=(s,t), and Xᵢ−aᵢ(b)=F Hᵢ for all three indices. These identities certify that substitution by a and b gives mutually inverse maps between ℂ[X]/(F) and ℂ[s,t]. Together with ∇F(0)=0 they would give a counterexample without relying on a degree cutoff.",
    "compute": "At fixed degrees and sparse supports, equate coefficients in these identities and solve over the algebraic numbers. Check any solution by exact substitution before beginning a Lean blueprint. An inconsistent system excludes only its chosen ansatz; it is not evidence that P holds."
  }
}
