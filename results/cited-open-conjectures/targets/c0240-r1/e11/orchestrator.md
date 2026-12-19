{
  "action": "deepen",
  "reason": "Order 25 is the first order not covered by the reported binary certificates. Its 3,833 overlap-heavy ten-point complements are a finite target where the sparse-trace tests left unrestricted families unresolved.",
  "hypothesis": {
    "idea": "Every one of these complements D has unrestricted maximum 1,024. Test that bound directly, with no restriction on generators or traces.",
    "why": "Ten-bit columns independent on every translate of D certify the bound: two distinct compatible omissions lie in a common host, so their column XORs differ. Failure to find columns is inconclusive, but each D has at most 25,600 host-subset incidences, allowing an exact fallback.",
    "compute": "Try binary columns first and verify rank 10 on every host. For each unresolved D, enumerate omissions once, group them by their exact host mask M(X), and weight each mask by its number of distinct omissions. The two-host bound excludes any strict winner using a mask of size at most two. On the remaining masks, solve for a maximum-weight pairwise-intersecting collection, pruning only with certified upper bounds. If its weight reaches 1,025, output n, B, the maximal omissions, a common host shift for every pair including self-pairs, and the exact size of their downward closure."
  }
}
