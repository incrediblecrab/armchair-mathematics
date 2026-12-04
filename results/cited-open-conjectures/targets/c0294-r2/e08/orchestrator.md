{
  "action": "deepen",
  "reason": "At (5,7,3), the previous bound missed a contribution from the opposite side of the cut. Counting both sides raises the cut threshold to 6, while the expected score at the previously worst profile (3,3,4,4) is only 15·578840/35⁴ < 6.",
  "hypothesis": {
    "idea": "Every regular host at (5,7,3) has a three-per-class subset with W₃ < 6, which certifies 3-strong connectivity and hence Hamiltonicity.",
    "why": "Let A be the smaller cut side after at most two deletions. If |A|≤2, one vertex has semidegree at most 2 and contributes at least 6. For |A|=3,4,5, the upper bounds on total indegree into A are respectively 9,14,19, giving deficit at least 6 in each case. The bound 19 holds because five vertices either repeat a class, losing an internal arc, or meet every class, so a deleted vertex sends at most four arcs into A. For |A|=6 and two deletions, A contributes at least 5 by the earlier bound; the opposite seven vertices have total outdegree at most 19+14=33, contributing at least 2 more. For |A|≥6 and at most one deletion, the internal-arc bound alone gives deficit at least 6.",
    "compute": "Enumerate all sorted profiles in [0,7]⁴ of sum 14 with the exact transfer polynomial. If Nmax < 6·35⁴/15, report the certified count 35⁵−5Nmax/2, rounded up, of Hamiltonian subsets. Then test r=8 and above with the vertex score clipped at 6: clipping preserves the cut threshold and may improve the expectation. Re-enumerate profiles rather than assuming the clipped score is convex."
  }
}
