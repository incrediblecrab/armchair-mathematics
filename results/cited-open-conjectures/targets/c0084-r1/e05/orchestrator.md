{
  "action": "extremes",
  "reason": "The sharp B₈ example has only one surviving detector for J=S−{s₃}. Test that same parabolic at unrestricted rank and top codimension: signed triples let us vary rank symbolically rather than repeat a bounded scan.",
  "hypothesis": {
    "idea": "In type Bₙ with sₙ the sign change and J=S−{s₃}, some spacing of the marked absolute values eliminates the last maximal detector while preserving a positive witness.",
    "why": "Write m(A) for the maximal representative indexed by a signed triple A. For top w=m(C), let N_C(A) count left reflections t with tA≠A and m(tA)≤w. The interval I_w is a union of whole cosets, and the reflections fixing A contribute exactly ℓ(w_J) to the degree. Subtracting the degree at w gives q_w(m(A))=N_C(A)−N_C(C). Every reflection counted by N_C(A) touches a marked absolute value, so at most one index is free. For each signed relative order, its admissible positions can be counted by interval lengths.",
    "compute": "Encode those counts in Presburger arithmetic, first reproducing the unique detector in the logged B₈ example. Seek triples A,B,C with m(A)≤m(B)≤m(C) and N_C(A)=N_C(C)<N_C(B). Require N_C(tA)=N_C(C) for every t with m(A)<t m(A)=m(tA)≤m(C); the middle equality tests actual adjacency of maximal representatives, not just quotient adjacency. Minimize n for any solution, then reconstruct x,z,w and enumerate all n² left reflections to certify their degrees and the complete upward maximal-neighbor list. An unsatisfiable result rules out this parabolic family at every rank, not the general conjecture."
  }
}
