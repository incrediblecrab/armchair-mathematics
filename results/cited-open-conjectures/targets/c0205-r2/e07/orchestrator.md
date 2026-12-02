{
  "action": "deepen",
  "reason": "Target (k,n,x,y,ℓ,h)=(3,12,5,7,3,10). Here F is a matching, which gives an exact formula for the largest cut witnessing each heavy arc. This lets one test all ten arcs against the same completion without enumerating separators separately.",
  "hypothesis": {
    "idea": "No two-component heavy forest H in this class admits ten simultaneous witnesses. Test this in the split adjacency matrix augmented by the diagonal, with blocks [[P,F],[H,Q]] in X,Y order.",
    "why": "Fix heavy rows I and heavy columns J with H[I,J] containing exactly the target arc. Let U be the X rows zero on J in P, and W the Y columns zero on I in Q. The largest rectangle extending I×J with no other edge has row-plus-column count |I|+|J|+|U|+|W|−|F∩(U×W)|: each surviving matching edge costs exactly one endpoint. A count of at least 10 leaves at most two vertices in the separator.",
    "compute": "Enumerate H up to bipartition-preserving isomorphism and fix F independently to a standard three-edge matching. Impose the block degree sums: every Y outdegree is 4, and the five X indegrees are either (6,4,4,4,4) or (5,5,4,4,4), up to permutation. Solve for shared P,Q requiring each heavy arc to attain count ≥10 for some I,J. Require perfect matchings in P and Q, then contract them. For any hit, retain the arc list, verify reachability after every deletion of zero, one or two vertices, and extract a separator for each arc deletion."
  }
}
