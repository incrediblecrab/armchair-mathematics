{
  "action": "deepen",
  "reason": "Test a partial cone in which the horizontal section is dense but only the binary spike has full fibres. This preserves the spike’s dependencies inside each graph flat and puts the mixed flags into the discriminant of one actual matroid, rather than a formal mixture.",
  "hypothesis": {
    "idea": "Take N=PG(5,q), q=2 or 4, and D={e_i,e_i+1 : 1≤i≤6} in its binary subgeometry, where 1 is the all-ones vector. Over Q=q^k retain the apex, every horizontal point [v:0] of N, and [v:a] for v in D and a in F_Q, using the displayed representatives for D. Truncate to rank six. Also vary D by keeping j=1,…,6 complete spike legs.",
    "why": "The dense section has Möbius magnitude q^15, while five independent fibre directions permit order Q^5 graph hyperplanes. Thus Q near q³ is a concrete crossover to test, not an assumption that the two endpoint polynomials add.",
    "compute": "Compute A(Q), B(Q), C(Q) exactly for each base and leg count. Below the truncation top, an apex flat is indexed by a base subspace U. An apex-free flat is a graph over U of a map f:U→F_Q linear over F_q. For K=ker f and c=dim(U/K), its projected points are (D∩U)∪(N∩K); retain the pair only if these span U, and weight it by ∏_{i=0}^{c−1}(Q−q^i). Use lower-interval flags to aggregate these multiplicities in the defining inversion. Isolate the negative intervals of B²−4AC and check whether any contains a power q^k, rather than sampling extension degrees. Verify any hit independently from all 32 proper-rank flag counts."
  }
}
