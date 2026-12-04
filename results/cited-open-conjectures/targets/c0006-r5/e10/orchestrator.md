{
  "action": "deepen",
  "reason": "At (6,6), an avoider on 28 vertices would disprove the conjecture. A matching argument forces several disjoint increasing red paths without assuming their vertices are consecutive, giving a stronger search restriction than anchoring one seven-vertex path.",
  "hypothesis": {
    "idea": "Split the search by whether all 28 vertices can be covered by four increasing red paths. If not, five such paths suffice, and each must pass through a different vertex of one blue 5-clique.",
    "why": "Build a bipartite graph with edge i_L j_R for each red i<j. Any vertex cover must represent at least 23 distinct original vertices: the unrepresented vertices form a blue clique, and six would give AP₆. By König's theorem there is a matching of size at least 23. A size-24 matching gives four disjoint paths. Otherwise a minimum cover has size 23 and represents 23 distinct vertices. Label these L or R according to the copy selected, and label the five omitted vertices Q. Every red arc starts in L or ends in R, so no increasing red path can visit Q twice. The five paths from a size-23 matching therefore each have the form L* Q R*.",
    "compute": "At N=28, test the four-path branch first, splitting by unordered path lengths summing to 28 but allowing every interleaving. Force consecutive edges of each path red and endpoints of every six-vertex path segment blue. In the five-path branch, encode one Q per path and the cover rule on every red edge; impose the AP₆ constraint on Q plus each outside vertex immediately. Retain the full forbidden-copy constraints in both branches. For any satisfying colouring, output its red edge list and independently count red MC₆ and blue AP₆ over all 376,740 six-subsets; both counts must be zero."
  }
}
