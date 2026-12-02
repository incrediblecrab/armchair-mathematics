{
  "action": "deepen",
  "reason": "The direct sum PG(8,q) ⊕ V₈ has a reported root collision at −1 only in the limit. Rather than increase q again, change the finite matroid one rank layer at a time while preserving its total rank. This tests whether coupling the summands splits those roots off the real axis.",
  "hypothesis": {
    "idea": "Take M=PG(8,q) on S and N=V₈ on T. For A⊆S, B⊆T and j=0,…,4, set r_j(A∪B)=r_M(A)+r_N(B)+min{9−r_M(A), |B|−r_N(B), j}. Start with j=1, the smallest departure from the certified direct sum.",
    "why": "These are matroids: r_j is the ninth Higgs lift from Q=(loops on S)⊕N toward L=M⊕N^{+j}, where the elongation N^{+j} has rank min{|B|,r_N(B)+j}. Every Q-flat is an L-flat, and r_j=min{r_Q+9,r_L}. Thus the perturbation changes how dependencies in T interact with missing rank in S, not the rank of either endpoint of the full lattice.",
    "compute": "Every flat intersects S in a projective flat. Enumerate types (a,B) by projective rank a and the 256 subsets B, retaining exactly those for which every outside point raises r_j. For C⊇B, the number of upper flats of retained type (b,C) is the Gaussian binomial [9−a choose b−a]_q. Use these multiplicities in BH*=R to compute Γ symbolically in q. Isolate positive q where its degree or square-free root count can change, and test prime powers in the resulting regions and at the boundaries. Certify any hit at an explicit (j,q) by an exact Sturm count on H* after removing zero factors and taking the square-free part."
  }
}
