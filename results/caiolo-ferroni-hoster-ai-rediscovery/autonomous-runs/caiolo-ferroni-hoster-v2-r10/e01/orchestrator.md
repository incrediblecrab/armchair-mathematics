{
  "action": "swarm",
  "reason": "Start with an exact rank-5 screen across several families, while searching higher ranks where the screen does not apply. Rank 5 is especially tractable: writing H*=a(1+x)^4+b x(1+x)^2+c x^2, the integer inequality b²<4ac certifies a nonreal zero.",
  "hypothesis": {
    "idea": "Prioritize matroids with uneven flat sizes: truncations of direct sums of unequal uniform matroids, nested matroids, and graphic matroids formed by gluing cliques along small separators.",
    "why": "In rank 5, c=H*(-1)=1-f₂-f₄+f₂,₄, where f₂,₄ counts incident rank-2 and rank-4 flats. This gives a concrete target: vary those incidences and test whether 4ac overtakes b².",
    "compute": "For each explicit matroid, set h(top)=1 and work downward. For d=rank(top)-rank(F), compute h(F)=(-x)^d-Σ_{G>F}(-1)^j(1+x+⋯+x^j)h(G), with j=rank(G)-rank(F). This follows by clearing the incidence inverse in Definition 2.4 and needs no interval Möbius tables. Use exact root counts on h(bottom) for higher ranks; recheck any failure directly with the stated kernel definitions."
  }
}
