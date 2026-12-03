{
  "action": "deepen",
  "reason": "Couple the exposed-link and triangle-rich-core arguments at an edge of a K₄-free graph. They currently control different distributions; counting the same rooted triangle under both may connect them.",
  "direction": "bound",
  "hypothesis": {
    "idea": "For an edge uv, expose the independent set outside {u,v} ∪ C, where C = N(u) ∩ N(v). The pages C are independent. If h pages and a endpoints have no exposed blocker, the conditional partition function is exactly 2^h + a, with a ∈ {0,1,2}.",
    "why": "The conditional probability of occupying an endpoint is a/(2^h+a), while each unblocked page is occupied with probability 2^(h−1)/(2^h+a) when h>0. These formulas compare endpoint suppression and page occupancy under the same exposure, without assuming independent blocking events.",
    "compute": "In the triangle-rich core, sample a uniform vertex x and then a uniform edge uv in N(x), independently of the independent set. Double-count the event x is occupied using the book formula, retaining the exact flag weight 1/e(G[N(x)]) rather than losing a factor D^ε to incidence bounds. Compare with exposure outside N[x]. Target a quantitative constraint on simultaneous page blocking and endpoint availability when k=o(log D); distinguish identities that merely recover the one-root occupancy bound."
  }
}
