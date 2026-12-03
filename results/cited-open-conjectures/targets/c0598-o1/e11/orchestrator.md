{
  "action": "deepen",
  "reason": "The biclique search required a residual cycle for each guard pair. Evasion requires more: that cycle must lie in the component containing the actual robber reply. Opposite-shore guards can switch from any pair (a,b) to any pair (a′,b′) in one turn via a→b′ and b→a′, so these component requirements can be tested together.",
  "hypothesis": {
    "idea": "In the remaining triangle-meeting biclique case, some three-cop move leaves no reply that can survive every choice of two stationary guards.",
    "why": "At any winning robber state, freeze any two cops u,v. The robber is confined to its component H of G−(N[u]∪N[v]). If H is chordal, the third cop can enter H and win. Thus H must contain an induced C₄, C₅ or C₆. This holds for all three choices of guard pair at the same robber vertex. Since H is connected and P₆-free, a shortest path from that vertex to the required cycle has at most four edges.",
    "compute": "Start with the surviving triangle-meeting seeds. For each proposed reply to a shore switch and third-cop move, require all three rooted cycle witnesses, allowing shared vertices and all legal attachments. Branch on missing witnesses rather than rejecting a reply merely because its witness is absent from the current seed. Discard a branch on a certified contradiction; test any explicit finite survivor by induced-P₆ enumeration and the unrestricted three-cop fixed point."
  }
}
