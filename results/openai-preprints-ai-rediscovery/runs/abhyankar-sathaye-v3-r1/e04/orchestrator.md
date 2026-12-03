{
  "action": "deepen",
  "reason": "Test a different obstruction that is compatible with irreducibility of every fiber: a fixed-point-free symmetry of the zero fiber. This gives a concrete Lean target without assuming a degree bound on a completion.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove that if F(0) ≠ 0 and some prime p divides the total degree of every nonconstant monomial of F, then QuotientIsPolynomialRing n F is false.",
    "why": "Scaling all variables by a primitive p-th root of unity preserves F. Every orbit on F = 0 has size p because the only fixed point in the ambient space is the origin. After reduction to a suitable finite field of size q coprime to p, the quotient isomorphism would instead give exactly q^(n−1) points, a contradiction.",
    "compute": "Prove the finite-field orbit lemma first. Then descend the two polynomial maps witnessing the quotient isomorphism, their inverse identities, and the root of unity to one finitely generated ℤ-algebra. Invert p, F(0), and ζ−1 before taking a finite residue field so that the action remains free."
  }
}
