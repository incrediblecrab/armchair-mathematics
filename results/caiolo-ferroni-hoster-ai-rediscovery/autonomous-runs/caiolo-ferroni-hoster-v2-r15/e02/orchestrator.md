{
  "action": "deepen",
  "reason": "Test non-pencil projective restrictions at rank 9 and above. A quotient-space count makes an exhaustive binary rank-4 core search feasible without enumerating the flats of each high-rank matroid.",
  "hypothesis": {
    "idea": "Take V=K⊕Q over F_q and let D be a spanning subset of PG(Q). Keep every projective point whose projection represents a point of D, and either keep or delete PG(K). An asymmetric D with several overlapping deleted subspaces may produce nonreal gamma roots.",
    "why": "Unlike a pencil, D can have several distinct intersection patterns. Increasing dim K tests the same pattern at higher ranks, where the rank-7 cubic separator certificates do not apply.",
    "compute": "Budget 30 runs. Start with q=2, dim Q=4, all spanning D up to GL(4,2), both kernel choices, and total ranks 9 through 16; then sample rank-5 cores. Index flats W by (U,a)=(projection of W, dim(W∩K)). For U≠0 require D∩PG(U) to span U; for U=0 allow only a=0 if the kernel was deleted. Inside (U,a), each admissible (B,b) with B≤U and b≤a has multiplicity [a choose b]_q q^((a−b)dim B), by choosing the kernel intersection and a lift map. Use these counts and rank dim U+a to compute H*=A⁻¹V from the log. Screen gamma polynomials by exact squarefree Sturm counts. For any failure, record D and dim K explicitly and independently recompute H* by signed reversed characteristic-kernel inversion before reporting it."
  }
}
