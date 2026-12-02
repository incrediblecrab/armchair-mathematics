{
  "action": "team",
  "reason": "Start with three exact searches. Two use inexpensive necessary conditions for permutation characters; the third tests the full condition so it can detect failures those inequalities miss.",
  "hypothesis": {
    "idea": "Test cyclic stabilizer nesting for C4 and C6, overlap of fixed sets for the quaternion group Q8, and full permutation-character membership for D8 and (C2)^3.",
    "why": "Write f(g)=φ[1](g). For a permutation character, f(g)≤f(g^a) because every point fixed by g is fixed by g^a. Q8 gives a stronger test: with z=−1 and ij=k, one needs f(i)+f(j)≤f(z)+f(k). Indeed, the i- and j-fixed sets both lie in the z-fixed set, and their intersection lies in the k-fixed set. These are obstructions to being a permutation representation, not merely tests for a negative trace.",
    "compute": "Enumerate small full-dimensional hulls of one or more lattice orbits, including actions with no common fixed lattice point. For each conjugacy class compute F_g(t)=det(I−tρ(g))∑_{k≥0}#((kP∩M_k)^g)t^k exactly from the fixed cone. Use F_g(1), after cancellation, for the cheap obstruction tests. For the full test, ask whether f is a nonnegative integer sum of the characters g↦#(G/H)^g over subgroup conjugacy classes H. Promote a hit only after verifying that every F_g is polynomial and decomposing every coefficient character into irreducibles with nonnegative integer multiplicities. Retain the vertices, lattice, generator matrices, and exact obstruction."
  }
}
