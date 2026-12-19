{
  "action": "deepen",
  "reason": "A counterexample in an untested kernel must contain enough independent cycles made entirely of direct edges. This gives a filter before enumerating chain parities and excludes an infinite class, not just the next kernel size.",
  "hypothesis": {
    "idea": "Let p be the number of kernel leaves, c the kernel cycle rank, and h the cycle rank of the subgraph of direct edges. A violation requires both S > p+c−h−2 and h > Σ_{v: d_v≥3}(√(2d_v)−2)−1. In particular, no kernel with at least 12 edges and h=0 can fail.",
    "why": "Extend a maximal forest of direct edges to a kernel spanning tree. Exactly c−h omitted chains are subdivided; cutting each at one end produces a distinct new leaf while retaining all p original leaves. Thus n−2rad ≥ p+c−h−2. For the second filter, if every chain is subdivided then S=Σ_v(1−√(d_v/2))² over kernel vertices. Making uv direct changes S by −2(1/√d_u−1/√2)(1/√d_v−1/√2), which is nonpositive between branches and at most √2−1 per leaf. Substitution gives the stated necessary bound on h.",
    "compute": "Search from 12 kernel edges upward, grouping direct-edge sets up to symmetry. Apply the h filter first, then compute S exactly and discard sets with S ≤ p+c−h−2. For survivors, enumerate reduced chain parities and compute every eccentricity. Certify any strict hit with its edge list, radius and exact degree-pair sum; otherwise report the largest fully exhausted size and the closest survivor."
  }
}
