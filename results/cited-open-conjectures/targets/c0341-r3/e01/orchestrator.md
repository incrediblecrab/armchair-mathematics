{
  "action": "swarm",
  "reason": "The k=1 case follows from Grötzsch’s theorem. Start at odd girth 7, but test each candidate at k=(g-3)/2 for its actual odd girth g: this is the strongest applicable bound.",
  "hypothesis": {
    "idea": "Search three families in parallel: nonuniform subdivisions of small planar cores, planar graphs with mostly quadrilateral faces and several odd faces, and graphs formed by gluing near-tight examples along a shared path.",
    "why": "These test distinct obstructions: overlapping shortest odd cycles, constraints between odd faces, and incompatible coloring distributions on a shared boundary. A concrete subdivision seed is K4 with two opposite edges left intact and the other four replaced by paths of length 3; all four triangles become 7-cycles.",
    "compute": "Verify planarity and odd girth, then solve the fractional-coloring dual, allowing unequal vertex weights. Certify a hit with the edge list, nonnegative integer weights w, and an exact maximum independent-set weight M satisfying k·sum(w) > (2k+1)·M. Failure of a single (2k+1:k)-coloring search is not a certificate."
  }
}
