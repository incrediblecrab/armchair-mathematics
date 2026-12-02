{
  "action": "deepen",
  "reason": "The (9;3,3) pencil passes, but it has rank-four lifts with the same contraction and different flat lattices. Dualizing gives one-element extensions of the tested matroid without changing its rank. This isolates a change the pencil search could not detect.",
  "hypothesis": {
    "idea": "Let N have m_ij generic columns supported on coordinate pairs {i,j} in four dimensions, with algebraically independent nonzero entries. Start with m_12=10, m_13+m_23=3, m_14+m_24=3, and m_34=0, testing every split. Use M=N*.",
    "why": "The coordinate hyperplanes 123 and 124 each contain 13 elements and share a 10-point line. Contracting any 12-column gives exactly the (9;3,3) pencil for every split. Before contraction, however, the splits control the lines inside those hyperplanes and how many points lie in the crossing planes 134 and 234. Thus the two large hyperplanes stay fixed while their flag contributions vary.",
    "compute": "Compute r_N(Y) exactly by maximum matching from the columns of Y to their allowed coordinates. For X=E\\Y use r_M(X)=|X|−4+r_N(Y); X is flat iff deleting any column of Y preserves r_N(Y). Evaluate QH*=R on occupancy vectors, weighting each upper vector v above u by ∏ binom(m_ij−u_ij,v_ij−u_ij). After the 16-element seeds, vary the shared-line size and both side totals, then allow m_34>0. Certify any failure by reporting the six multiplicities, the exact gamma polynomial, and a negative-root Sturm count below its square-free degree."
  }
}
