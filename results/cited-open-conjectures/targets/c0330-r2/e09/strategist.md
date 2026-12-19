[
  {
    "idea": "Test the odd-order P4 case (s,k,n)=(4,4,17) for a host with a 4-clique C adjacent to all but two or three of the other vertices.",
    "why": "The odd-order path benchmark is sat(13,P4)=8, so 65 host edges suffice to beat the conjectured 66. The exceptional vertices could participate in alternative centers without paying the cost of the triangle in the standard odd-order construction.",
    "compute": "Let L be the common neighborhood of C and X the exceptions. Target-freeness forces G[L] to be a disjoint union of stars, triangles and isolates: these are exactly the connected possibilities with no P4 subgraph. For |X|=2 enumerate every such component multiset on 11 vertices; for |X|=3 first test those on 10 vertices with components of order at most three. Enumerate G[X] and label each vertex of C and L by its neighbor subset in X, modulo component symmetries. Prune above 65 edges or at a universal vertex. Test every surviving graph, before and after each missing-edge addition, for a 4-clique whose common neighborhood contains a P4.",
    "progress_signal": "Record the minimum number of unrepaired pairs among target-free hosts under budget, separately for each link type. Zero gives an edge list and a center plus ordered path for every missing edge; exhaustion excludes only the specified families."
  },
  {
    "idea": "At (s,k,n)=(4,3,15), look for a complement F that is the line graph of a tree or a connected unicyclic graph B with 15 edges.",
    "why": "K4 ∨ P3 is K7 minus one edge. Thus seven base edges give a forbidden copy exactly when they have at most one incident pair. A repair needs exactly two incident pairs, so it has only two possible forest shapes. High-degree vertices of B contribute many complement edges, while disjoint base edges can supply the rest of a repair.",
    "compute": "Generate B from the unlabeled 16-vertex trees and from 15-vertex trees by adding one nonedge. Keep only sum_v binom(deg_B(v),2) >= 51: the conjectured host count is 55 out of 105 pairs. Reject B if it contains a seven-edge matching or a P3 disjoint from a five-edge matching. For each incident pair of base edges, require a seven-edge selection of shape P4 plus four disjoint K2s, or two disjoint P3s plus three disjoint K2s, with the specified pair consecutive in a path. Test each shape by removing its path vertices and computing a maximum matching.",
    "progress_signal": "The number of incident pairs covered by these selections is the exact repair count, not a clique proxy. Full coverage certifies the complement of the line graph as a counterexample; retain the seven base-edge IDs for each repair."
  },
  {
    "idea": "Search for long-path repairs in hosts on two cyclic layers, starting with (s,k,n)=(4,6,16) and (4,7,18).",
    "why": "One layer can supply high-degree center vertices while the other supplies path vertices. A single repair then certifies an entire orbit of missing pairs. Distinct cyclic shifts of a neighborhood allow this sharing without requiring twins or a nearly universal clique.",
    "compute": "Use two copies of Z/q for q=8,9. Choose an inverse-closed set of nonzero adjacency offsets within each layer and an arbitrary offset set between layers; require the latter to have no nonzero period so its rows are distinct. There are only 65,536 and 131,072 masks before filtering. Keep hosts with at most 64 and 74 edges respectively, since the path benchmarks are 11 and 13. Enumerate all 4-cliques and search their common neighborhoods for an ordered k-vertex path. Reject an original copy; otherwise repeat after adding one representative of every missing-pair orbit, allowing new centers through its endpoints.",
    "progress_signal": "Report the fewest failed offset orbits among target-free hosts under each cap. A zero supplies three offset sets defining the host and one center/path witness per orbit; translation gives the certificate for every missing pair."
  }
]
