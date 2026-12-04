{
  "action": "deepen",
  "direction": "notP",
  "reason": "Test a scaling version of the wheel overlay at fixed r=4. The key change is to put a triangle-free graph of unbounded chromatic number in the hub neighborhoods, rather than increase the number of copies of a fixed wheel. The independent-set count remains exactly tractable.",
  "hypothesis": {
    "idea": "Use blocks B formed by joining b independent hubs to every vertex of a triangle-free graph H. Overlay t independently permuted block partitions on N vertices. Each block is K₄-free, and its independence polynomial is F(z)=(1+z)^b+I_H(z)−1, since an independent set cannot use both sides of the join.",
    "why": "Writing m=b+|V(H)|, the nominal average degree is D=2t(b|V(H)|+|E(H)|)/m. For fixed block parameters and N→∞ through multiples of m, the expected numbers of repeated edges and mixed triangles are O(1). Removing their vertices costs o(N) vertices and preserves average degree D−o(1), so the independence estimate is the decisive step.",
    "compute": "At s=⌈xN⌉ the exact expected independent s-set count is ([z^s]F(z)^(N/m))^t / binom(N,s)^(t−1). Seek a parameter sequence with D→∞, xD/log D→0, and a negative exponential rate, taking N→∞ separately at each stage. Start with independent blow-ups of high-chromatic triangle-free bases J: the substitution I_H(z)=I_J((1+z)^a−1) separates the blow-up scale a from the hub count b. Require a rate inequality along the sequence, not merely an improvement for one finite block."
  }
}
