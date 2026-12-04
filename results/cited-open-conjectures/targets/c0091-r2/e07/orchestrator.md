{
  "action": "deepen",
  "reason": "The split-`FFqbG` inequality gadget is a triangular prism with one triangle edge deleted and an external port at each exposed vertex. That points to a search over repeated edge replacements: small gadgets can be assembled to arbitrary depth while retaining an exact test for failure at four colours.",
  "hypothesis": {
    "idea": "A composition of two-port gadgets may admit unrestricted colourings but forbid, at four colours, the boundary pattern needed to restore its final edge.",
    "why": "For a deleted edge uv, record (u,x) and (v,y), where x and y stand for the missing neighbour colours. Properness leaves exactly seven equality patterns up to colour renaming. Each pattern is impossible, feasible only unrestrictedly, or feasible at four, so there are at most 3^7 signature pairs. These signatures compose exactly: match boundary colours by permutation at four, or use fresh internal colours in the unrestricted case. Restoring uv tests precisely x=v and y=u.",
    "compute": "Seed the search with oriented edge deletions from connected cubic graphs through order 12 and from GP(7,2). Use cubic templates through order 10 with one marked output edge and one or two other edges replaced independently by known gadgets. Saturate the signature pairs, keeping a smallest construction for each. If the restored-edge pattern is feasible unrestrictedly but not at four, expand the construction, output its adjacency list and a checked colouring, and independently certify four-colour UNSAT. If saturation gives no hit, it excludes every depth of this grammar."
  }
}
