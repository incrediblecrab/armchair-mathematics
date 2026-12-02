{
  "action": "swarm",
  "reason": "Rank 5 gives a cheap exact test: for a palindromic quartic written as a(1+x)^4 + bx(1+x)^2 + cx^2, b² < 4ac certifies nonreal zeros. Search there first, but include higher ranks so the search does not depend on quartics being the first failures.",
  "hypothesis": {
    "idea": "Test independently tunable flat sizes in nested matroids, truncations of direct sums of uniform matroids, and graphic matroids formed by gluing cliques along a common edge.",
    "why": "These families allow a dense flat and its complement to grow at different rates. That tests coefficient regimes missed by varying only the size of a uniform matroid or projective geometry.",
    "compute": "For each flat interval F<J of rank difference d, compute χ_FJ(t)=Σ_{F≤U≤J} μ(F,U)t^{rk(J)−rk(U)} and A_FJ=(-1)^d x^d χ_FJ(1/x)/(x−1). Set H_GG=1 and recurse H_FG=Σ_{F<J≤G} A_FJ H_JG. Use the quartic discriminant screen at rank 5 and exact Sturm counts on the square-free part in higher ranks. Recompute any hit from the explicit lattice of flats before accepting it."
  }
}
