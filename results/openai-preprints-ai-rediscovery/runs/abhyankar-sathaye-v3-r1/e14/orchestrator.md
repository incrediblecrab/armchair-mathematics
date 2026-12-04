{
  "action": "deepen",
  "reason": "Test factoriality through intersection multiplicities. This can rule out a polynomial quotient even when every fiber is smooth and irreducible, and it requires neither a guessed coordinate chart nor a degree bound.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Let A be a complex polynomial ring, let a,b be coprime, and factor a into distinct irreducible factors aᵢ with multiplicities. If S=A[z]/(az−b) is a polynomial ring, the integer matrix M indexed by minimal primes 𝔭 of (a,b) and by the factors aᵢ, with entry length(A𝔭/(aᵢ,b)), must be square with determinant ±1.",
    "why": "S[1/a]=A[1/a]. Modulo complex scalars, the units of this localization have two free abelian bases: the aᵢ from A and the prime factors of a in S. The change-of-basis entries are orders of vanishing. Since S/(aᵢ)=(A/(aᵢ,b))[z], those orders are the stated local lengths.",
    "compute": "Prove the one-factor case in Lean first: if a is irreducible and S is polynomial, every prime factor of a in S becomes c·a^m in A[1/a]; positivity of its order in S forces m=1 and a stays prime. Thus A/(a,b) must be a domain. Check a=y²−x³, b=x: the residue is ℂ[y]/(y²), so the quotient is excluded despite all fibers being smooth and irreducible. Then formalize the exponent matrix and local-length identification for multiple factors."
  }
}
