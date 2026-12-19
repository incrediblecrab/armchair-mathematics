{
  "action": "deepen",
  "reason": "At (9,4), the K₂₇ witness is one vertex short. A matching constraint reduces the unrestricted K₂₈ search to at most 1,430 neighborhood words per ordered rank split, without assuming the witness’s structure.",
  "hypothesis": {
    "idea": "Search around a maximum-blue-degree vertex v. In circular order after v, split its blue neighbors S into longest-increasing-blue-path ranks A and B. Every blue edge within S goes from an earlier A to a later B: a three-vertex blue path in S would close a blue perimeter through v.",
    "why": "The degree bound gives |S|=15 or 16. Since a red nine-clique is forbidden, the bipartite blue graph on S has independence number at most eight. By König’s theorem it has a matching of size at least |S|−8, saturating the smaller rank class. For an 8+8 split, every prefix must therefore have at least as many A’s as B’s, leaving just 1,430 Catalan words. For an 8+7 or 7+8 split, allowing the single unmatched vertex in the larger class also leaves at most 1,430 words per split.",
    "compute": "Enumerate these words and retain every possible cut for the original linear order; reject a word/cut only if forced red edges already give either alternating traversal. Insert the outsiders symbolically. For each outsider w, its blue neighbors in S must be all before w or all after w in the circular order starting after v: one on each side gives a blue perimeter with v and w. Enforce full four-perimeter avoidance, both red orientations, and 15-regularity in the degree-15 branch. For any model, output the ordered blue edge set and independently count forbidden copies on all 6,906,900 nine-sets and 20,475 four-sets. Claim exclusion only with checked proofs covering every surviving branch."
  }
}
