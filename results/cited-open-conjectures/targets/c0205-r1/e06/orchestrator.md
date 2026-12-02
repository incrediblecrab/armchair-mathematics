{
  "action": "deepen",
  "reason": "A leaf-cut argument eliminates the entire 12-heavy-arc branch at (k,n)=(4,14). That leaves one degree profile for an unrestricted search of this order.",
  "hypothesis": {
    "idea": "Test whether a counterexample exists with seven X, seven Y, a four-edge X→Y matching, and an 11-edge heavy forest. Every Y must have outdegree 5 and every X indegree 5.",
    "why": "The logged bounds force z=0, 11≤h≤12 and 4≤t≤5. If h=12, the forest must be two seven-vertex paths. Each path attains m+f=8, so a tail leaf u must attain charge 7 in its witness: |R|=8 and |L|=3. Reverse the digraph for a head leaf. Besides its unique heavy arc, u sends at least four arcs into Y within the five vertices (L−{u})∪S. Thus those five contain at most one X. If that X lies in L, all four of its arcs must enter Y, impossible since a size-four matching among t≤5 interface edges gives maximum interface degree at most two. Otherwise L−{u} consists of two Y tails whose heavy neighbors must all lie in S∩X. Neither tail is isolated, so they are sibling leaves at the same head, impossible in either path. For h=11, the degree counts force exactly the proposed profile.",
    "compute": "Fix the interface matching. Enumerate three-component heavy forests up to permutations preserving that matching, including isolated copies. For each forest, solve for the two loopless internal adjacency matrices with their exact row and column sums and a compatible sole-crossing cut for every heavy arc. On a hit, publish adjacency masks, check all 470 vertex-deletion sets of size at most three, and give a deletion witness for each of the 63 arcs. On exclusion, retain the orbit generator, counts, and replayable proofs."
  }
}
