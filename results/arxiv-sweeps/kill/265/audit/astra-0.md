{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Conjecture 1.2. For every N there is a basis of ℂ[x₁, y₁, …, x_N, y_N], consisting of bihomogeneous polynomials, such that every Garsia–Haiman module GH^S_λ, λ ⊢ N, is spanned by a subset of this basis. Equivalently, the Garsia–Haiman modules GH^S_λ, λ ⊢ N, generate a distributive lattice of subspaces of ℂ[x₁, y₁, …, x_N, y_N].",
  "reason": "Notation 2.1 gives the cell bounds “0 ≤ b ≤ l, 0 ≤ a < λ_b”, and §2.3 defines the module as “the span of all partial derivatives of Δ_λ”; reordering the determinant columns changes only its sign. The shapes (5,1), (4,2), (3,3), (2,2,2) all partition 6, and summing their cell coordinates gives determinant bidegrees (10,1), (7,2), (6,3), (3,6), respectively, all permitting derivatives with output bidegree (2,1). For A = D_(5,1) ∩ D_(4,2), B = D_(3,3), and C = D_(2,2,2), distributivity requires A ∩ (B+C) = (A ∩ B)+(A ∩ C). Taking a bidegree commutes with sums and intersections of bigraded spaces, so the checker’s dimensions 40 and 31 contradict that equality even without the reported fixed-space gap of 7 versus 4. The paragraph after Conjecture 1.2 reports a proof for “the diagrams with at most two rows (Corollary 4.24)” and says the conjecture “is known for hook shapes after [ARR],[Arm] and was verified by computer for N ≤ 5”; none covers this mixed family containing the three-row non-hook (2,2,2), and no such witness is reported.",
  "check_next": "In the common basis of 126 monomials x_i x_j y_k with i ≤ j, form the four derivative spaces using total differentiation orders (8,0), (5,1), (4,2), and (1,5), respectively. Verify the two lattice-expression dimensions 40 and 31 by exact rational row reduction."
}
