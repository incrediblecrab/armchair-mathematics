{
  "action": "deepen",
  "reason": "Over F₄, deleting one edge from K_{a,b} adds exactly two points to the retained configuration. Both lie outside the spans of the two original affine geometries. This gives a controlled test beyond the graph-deletion density bound: compare the same matroid before and after adding those two points.",
  "hypothesis": {
    "idea": "Test rank-r truncations of the projective columns given by proper F₄×-colorings of K_{a,b} minus one edge ij, with a,b≥4. Vary a and b independently; use the complete bipartite graph as the control.",
    "why": "Write F₄×={1,ω,ω²}. If one side is monochromatic, the columns form two charts: (1_a,ω1_b+u) for u∈F₂^b and (ω1_a+v,1_b) for v∈F₂^a, taken projectively. If neither side is monochromatic, the sides must share a color because only three colors exist. That color can occur only at i and j. Normalize it to 1: the remaining left vertices must all have color ω and the remaining right vertices ω², or vice versa. These are the only two added points. Thus the perturbation is exact, not a density approximation.",
    "compute": "First enumerate actual flats for (a,b)=(4,4),(4,5), with and without the missing edge, and compute H* by incidence inversion. To scale, exploit that both extra columns lie in D=span_F₄{1_left,1_right,e_i,e_j}, of dimension four. Group pairs of binary affine flats by chart automorphisms fixing D pointwise; for each pair and each subset of the two extra columns, take the joint span and keep the configuration flats by closure. Use orbit incidence counts to scan 4≤a≤b≤16 and 7≤r≤min(15,a+b). Count distinct negative roots of the square-free part of Q by exact Sturm variations, treating zero separately. Recompute any failure by independent flag counts before reporting it."
  }
}
