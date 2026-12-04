{
  "action": "deepen",
  "reason": "Test the q=32 dyadic grid at the conjectured threshold. The q=16 result gives an exact pruning rule, and a violated-cut search can cover interior capacities without enumerating them individually.",
  "hypothesis": {
    "idea": "Some capacity matrix of total 188 on the existing product grid in G=(C₃₂⊕C₁₆)² admits no 96-term zero sum. Here D(G)=93 and ⌈93/32⌉=3, so such a matrix would refute the conjecture.",
    "why": "Under the natural reduction to q=16, any 48-term witness in the entrywise halved-and-rounded-down capacities doubles to a 96-term witness at q=32. If at most four entries are odd, the rounded total is at least 92, the decisive q=16 length. Thus only matrices with at least six odd entries escape this pruning rule.",
    "compute": "Enumerate all pairs of row and column margins (r,c) of total 96 whose respective group sums vanish. Search over nonnegative integer capacities m of total 188. For each margin pair require at least one cut (I,J) with m(I,J) ≤ r(I)+c(J)−97, where m(I,J) is the capacity in rows I and columns J. By integral max-flow this is exactly the condition that the pair cannot be realized. For any surviving matrix, publish its entries and independently compute the indexed coefficient [z^96 e₀]∏g(1+z e_g)^{m_g}; only a zero coefficient certifies a counterexample."
  }
}
