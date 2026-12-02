{
  "action": "deepen",
  "reason": "An explicit competitor at (n,k)=(72,23) ties the conjectured graph at traces 1 and 2 and has strictly smaller trace 3. The comparison works for every possible choice of S(95,46).",
  "hypothesis": {
    "idea": "Take H to be K_{48,48,48} minus a perfect matching. Explicitly, split each part into two halves indexed 1 through 24 and match corresponding indices in A₀–B₀, B₁–C₀, and C₁–A₁. Then H is 95-regular on 144 vertices. Each of the 72 deleted edges destroys 48 triangles, with no double counting, so T(H)=48³−72·48=107136.",
    "why": "The proposed join has 49·(95·46/2)+T(S)=107065+T(S) triangles, so it suffices to certify T(S)>71. Every 46-regular graph S on 95 vertices contains two edge-disjoint triangles. Indeed, deleting at most three edges cannot make S bipartite: for any partition X,Y, regularity gives 46·| |X|−|Y| |=2|e(X)−e(Y)|, so the odd order forces at least 23 internal edges. Find one triangle and then another after deleting its three edges: at both stages the minimum degree is at least 44, whereas a triangle-free nonbipartite graph on 95 vertices has minimum degree at most 2·95/5=38 by counting neighbors on a shortest odd cycle.",
    "compute": "For each of those two triangles, the sum of the common-neighbor counts over its three edges is at least 3·46−95=43: a vertex with q neighbors in the triangle contributes binom(q,2)≥q−1. This counts at least 41 distinct triangles sharing an edge with it, since only the chosen triangle is counted more than once. The two sets overlap in at most 3·3=9 triangles, as a pair of distinct edges determines at most one triangle. Thus T(S)≥2·41−9=73. The exact trace certificate is a₁=0 and a₂=144·95=13680 for both graphs, followed by a₃(join)−a₃(H)=6(T(S)−71)≥12>0."
  }
}
