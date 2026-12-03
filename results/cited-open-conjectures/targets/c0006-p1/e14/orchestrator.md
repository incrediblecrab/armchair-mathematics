{
  "action": "deepen",
  "reason": "Test (4,23) at the predicted 77 vertices. The earlier cyclic construction forced a blue clique as large as the allowed path. Using triples instead of pairs leaves one vertex of slack while still excluding red monotone cycles exactly.",
  "hypothesis": {
    "idea": "Take seven copies of each type in Z/11. Colour an edge blue iff its types have circular distance at most two. Form four consecutive packets on types {0,1,2}, {3,4,5}, {6,7,8}, {9,10}; shuffle each packet independently, concatenate them in cyclic order, and choose a cut for the physical order. Search for a shuffle and cut with no blue AP_23.",
    "why": "A red MC_4 could use at most one vertex per packet: two selected vertices in one packet would be cyclically consecutive and joined in blue. Its four types would therefore occur in cyclic order, with four forward gaps of at least three summing to eleven, which is impossible. The largest blue clique has 21 vertices, whereas an avoider may have a blue path on 22. Since ceil((4−1/2)·22)=77, a successful word refutes the formula.",
    "compute": "Search over orders of named occurrences within packets and over cuts. For each candidate, use the standard-orientation path recurrence to find a blue AP_23. If one exists, forbid the relative physical order of just those 23 occurrences: every word preserving that order preserves the same blue path. If none exists, output the cut word and independently recompute the exact red MC_4 and blue AP_23 counts. Exhaustion excludes only this family."
  }
}
