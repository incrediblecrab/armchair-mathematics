{
  "action": "extremes",
  "reason": "Even paths fail by exactly \(3/2-\u221a2\), while even cycles attain equality. Replacing a short segment of either by an irregular graph tests whether the path deficit can survive a branch, or cycle equality can break, at arbitrarily large order.",
  "hypothesis": {
    "idea": "Join marked vertices a and b by a new path of length L. Let the rest of the graph H be either connected, so the path closes a cycle, or have two components, so the path joins them. An irregular H may give R < rad.",
    "why": "For L at least twice the order of H, increasing L by two adds exactly one to both R and rad. Thus one even and one odd length test the entire long-path regime for each H, not just two sample graphs.",
    "compute": "Enumerate simple H on 2 through 7 vertices with distinct marks, one in each component if H is disconnected. For h vertices test L=2h and 2h+1. In the connected case the predicted radius is floor((L+dist_H(a,b))/2); in the disconnected case it is ceil((L+ecc(a)+ecc(b))/2), with eccentricities taken in the respective components. Compute all eccentricities by BFS and sum R exactly by endpoint-degree pair. Exclude even paths; for any strict failure return the marked edge list, L, eccentricities, and exact radical comparison."
  }
}
