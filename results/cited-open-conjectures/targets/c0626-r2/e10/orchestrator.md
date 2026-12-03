{
  "action": "deepen",
  "reason": "One finite test can cover all three untested 17-site profiles with twelve full sites, and larger supports too. It tests the 14-pick target directly rather than requiring a fifth pair.",
  "hypothesis": {
    "idea": "Four copies of each vertex of an affine tetrahedron in C₅³, together with any ten additional terms, attain every target b in C₅³ as a sum of exactly 14 terms.",
    "why": "In C₅⁷, suppose four disjoint full pairs have independent differences and the four remaining full sites project to a tetrahedron modulo their span. Taking four terms per pair gives 16 picks and can correct any error in that span. A quotient 14-sum at the required target therefore lifts to a 30-sum.",
    "compute": "Normalize the tetrahedron to 0,e₁,e₂,e₃. Encode an extra x as v(x)=(1−Σxᵢ,x₁,x₂,x₃) and the target as t=(14−Σbᵢ,b₁,b₂,b₃), modulo five. A j-term submultiset of extras with encoded sum u completes the target exactly when j plus the sum of the four least residues of t−u equals 14. Enumerate t up to coordinate permutation; only initial digit sums 4 and 9 need searching, since 14 already succeeds. Grow sorted multisets of extras to depth ten, allowing projected repetitions without a cap. Maintain attainable sums by j and prune a branch permanently at its first completion. A depth-ten survivor refutes only the tetrahedron hypothesis; report its ten terms and missed target, and require an actual 58-term lift with indexed N₃₀=0 before claiming a counterexample to the conjecture."
  }
}
