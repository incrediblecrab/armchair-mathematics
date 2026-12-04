{
  "action": "synth",
  "reason": "The last near miss cannot be locked by an outer attachment alone. Vertices 1 and 2 are interior. Once the two marked faces are rainbow, choose φ(1) outside {φ(3),φ(8)} to satisfy target 2. Target 1 already sees distinct φ(0),φ(3), so φ(2) can supply a third color. Neither choice changes what an outer vertex sees that still needs a witness.",
  "hypothesis": {
    "idea": "Search for a branching or cyclic cluster of unprotected vertices reaching the outer boundary, rather than prescribing another seam trace. Parameterize the search by the set U of unprotected core vertices.",
    "why": "For fixed U, it suffices to tip every bounded face disjoint from U. Adding those tips changes no target neighborhood and only adds rainbow requirements: every vertex outside U was already protected by a mark. Thus any failing marking remains failing after saturation.",
    "compute": "Start with 11–14-vertex disk cores, prioritizing U with an outer vertex of degree at least three and a branch or cycle in G[U]. Require each vertex outside U to lie on a bounded face disjoint from U. For each proposed U, solve exactly for a core coloring c satisfying every demand in U and rainbow on every bounded face disjoint from U. A successful c rules out all U that avoid its deficient vertices and meet every nonrainbow bounded face; block that whole class at once. For an unsatisfiable U, output the core faces and tips, verify the plane embedding, and independently certify unsatisfiability from the finished graph’s actual open neighborhoods."
  }
}
