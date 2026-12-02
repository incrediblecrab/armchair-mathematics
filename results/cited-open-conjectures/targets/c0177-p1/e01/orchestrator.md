{
  "action": "swarm",
  "reason": "The Petersen graph is a known obstruction. Test whether fragments of it can force incompatible colours when joined, while independently checking candidates that do not resemble Petersen.",
  "hypothesis": {
    "idea": "Join copies of the Petersen graph with an edge deleted, a vertex deleted, or an edge subdivided. Search for fragments that are colourable alone but impose incompatible conditions at their attachment vertices.",
    "why": "Deleting the radius-2 and radius-3 classes must leave a bipartite graph. Odd cycles inside a fragment can therefore force one of those colours near an attachment, where it may conflict with the same colour in another fragment.",
    "compute": "In parallel, test bridge and cyclic joins of Petersen fragments, small cubic graphs ordered by vertex count, and cubic graphs built from disjoint odd cycles plus a matching. For each candidate G, enumerate every set D with pairwise distances at least 4, then every set C disjoint from D with pairwise distances at least 3, using distances in G. The candidate fails exactly if every G-(C∪D) contains an odd cycle. Retain the edge list and a reproducible exhaustive certificate for any failure after checking simplicity, connectivity, maximum degree, and nonisomorphism to Petersen."
  }
}
