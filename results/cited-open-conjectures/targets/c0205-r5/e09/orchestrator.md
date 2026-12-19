{
  "action": "deepen",
  "reason": "Test a shared cap at k=3, but first narrow selected interbag matchings from three arcs to two. This makes the cap necessary for connectivity across those boundaries. Each remaining boundary arc then has a private cut regardless of the cap attachments: delete the cap and an endpoint of the other crossing arc.",
  "hypothesis": {
    "idea": "Use a tree on 2–5 indices. At each index i put bidirected triangles X_i,Y_i and a perfect matching X_i→Y_i. For each ordered tree edge ij put a matching Y_i→X_j of size two or three, with at least one of size two. Call this core C. Add one vertex z with arcs I→z→O, allowing I and O to overlap. Vary the matchings independently up to relabeling; do not assume equal labels or that z touches only leaves.",
    "why": "C survives any single vertex deletion because every bag remains strongly connected and every matching retains an arc. Thus adding z gives a strongly 3-connected digraph exactly when, for every S⊆V(C) of size at most two, I meets every sink strongly connected component of C−S and O meets every source component. The two attachment sets can therefore be searched independently before pairing them.",
    "compute": "Enumerate all inclusion-minimal hitting sets for the sink and source families, not just minimum-cardinality ones. Inclusion-minimality is exactly what makes each cap arc critical: removing its sole hit leaves a sink unable to reach z or a source unreachable from z. Pair the sets and discard any pair producing a (3,3) vertex, including z. For each survivor, test the remaining core arcs for criticality. Report a counterexample only with explicit adjacency rows, the strong-connectivity check for every deletion of at most two vertices, and a private cut for every arc."
  }
}
