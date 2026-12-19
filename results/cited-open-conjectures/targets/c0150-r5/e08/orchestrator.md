{
  "action": "deepen",
  "reason": "Order 23 is the smallest unresolved case. Removing the largest centroid branch last reduces each comparison to a short dot product, making an unrestricted search practical without discarding pairs from different branch profiles.",
  "hypothesis": {
    "idea": "Test whether any two of the 14,828,074 nonisomorphic trees of order 23 have equal stable principal specializations.",
    "why": "Every such tree has a unique centroid. Its branches form an unordered multiset of total size 22, each of size at most 11. Ordering rooted shapes by size and then canonical code gives each multiset exactly one record, even when its largest branch repeats.",
    "compute": "Work at q=3 modulo 2^61−1; all required denominators are invertible since 1<3^j<2^61−1 for 1≤j≤23. For each possible last branch U, precompute W_U(i)=L(z^i(S_U−F_U)). For each admissible multiset prefix, compute its rooted polynomial P=z∏_V(S_V−F_V) once. Appending U gives the residue ∑_i [z^i]P·W_U(i). Pool and sort all residues across profiles, checking the record count is 14,828,074. Regenerate tied records only. For each tie compare the integer polynomials D_23 S_T exactly; report a counterexample only with both canonical tree codes and their common polynomial."
  }
}
