{
  "action": "deepen",
  "reason": "A failing face marking can be recovered from its untouched vertices alone. This reduces the search from one bit per bounded face to one bit per core vertex and gives a structural pruning rule for the first untested core sizes.",
  "hypothesis": {
    "idea": "Search deletions from 4-connected sphere triangulations of order 16 and above for an untouched set U such that stellating every bounded face disjoint from U gives a counterexample.",
    "why": "If a marking fails and leaves U untouched, adding every bounded face disjoint from U preserves the touched vertices and only adds rainbow-face constraints. Failure therefore persists. Moreover, a failing U must contain a vertex with at least two neighbors in U. Otherwise, delete U and, at each deleted vertex, join up to three outside neighbors pairwise within its vacated star. The resulting graph is planar, so four colors suffice to make each selected set distinct. Each vertex in U can then supply a missing color to its sole neighbor in U, if needed, without affecting any marked face.",
    "compute": "Skip cores with a proper coloring satisfying every neighborhood. For the rest, enumerate U up to symmetry, requiring that every vertex outside U lies on a bounded face disjoint from U and that some vertex has two neighbors in U. Test exactly whether all faces disjoint from U can be rainbow while every u in U sees at least min(deg(u),3) colors; do not require properness elsewhere. For any UNSAT result, output the core embedding and U, construct the stellated graph, and verify an UNSAT proof independently against the original open-neighborhood constraints."
  }
}
