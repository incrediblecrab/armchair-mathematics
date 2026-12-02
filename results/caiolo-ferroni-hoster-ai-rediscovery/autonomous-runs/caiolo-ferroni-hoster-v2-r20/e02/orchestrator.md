{
  "action": "team",
  "reason": "The projective cases already certified do not settle what happens when two geometries meet at a deleted point. Test that rank-nine quartic first, alongside two families with different sources of flat-density imbalance.",
  "hypothesis": {
    "idea": "Test three families independently: (1) PG(4,q) ⊕₂ PG(4,s); (2) graphic matroids of two cliques sharing K_k, for k=2,3, with unequal clique sizes; (3) rank-nine nested matroids on blocks A,B,C whose independent sets satisfy |I∩A|≤3, |I∩(A∪B)|≤6, and |I|≤9.",
    "why": "The first family is the next untreated projective 2-sum: its gamma quartic can have two nonreal conjugate pairs even with positive discriminant. The clique and nested families test whether concentrating density on one side of a separator or at one level of a flag can break real-rootedness.",
    "compute": "For (1), index flats by the two component ranks and whether both flats contain the gluing point. Use Gaussian binomials for subflat counts; deleting the point removes only the singleton gluing flat. Test unequal prime powers as well as q=s. For (2), group connected partitions by permutations of the shared and private vertices. For (3), group flats by block counts and vary the three sizes independently, including one large block at a time. Compute H* by signed reversed-kernel inversion. For each gamma polynomial, remove repeated factors and use an exact Sturm count on (−∞,0), comparing with the squarefree degree. Recompute any failure at its explicit parameters and retain the integer polynomial and Sturm variations."
  }
}
