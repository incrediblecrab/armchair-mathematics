{
  "action": "extremes",
  "reason": "Start where the independence bound is tight. There, a fractional coloring at 8/3 must use only maximum independent sets and give every vertex marginal exactly 3/8. This makes the conjectured extension easier to test than on graphs with slack.",
  "hypothesis": {
    "idea": "Use the 8-cycle labeled 0 through 7 in cyclic order, with chords 0–4 and 1–5. Test this block, then join copies by matching edges between their degree-two vertices, retaining only planar triangle-free graphs.",
    "why": "The block is planar by drawing the chords on opposite sides of the cycle. Its only possible independent 4-sets are the two alternating sets, and each chord destroys one; {0,2,5} certifies α=3. Thus any distribution achieving marginals at least 3/8 on joined copies must select exactly three vertices per block. The joining edges may make those local choices incompatible.",
    "compute": "Enumerate joins in increasing block count, starting with asymmetric matchings. Test exact rational feasibility on compatible tuples of independent triples. For any infeasible graph, report its edge list, a planar embedding, and nonnegative integer vertex weights w; compute M=max_{I independent} w(I) exactly and require 8M<3Σ_v w(v). This certifies χ_f>8/3 and refutes the conjectured extension, not the historical claim that it was conjectured."
  }
}
