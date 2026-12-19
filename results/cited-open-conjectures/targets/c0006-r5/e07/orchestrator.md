{
  "action": "synth",
  "reason": "The 27-, 32-, and 38-vertex witnesses can each test several new parameters. Replacing vertices by consecutive blue cliques preserves red cycle avoidance, while allowing simultaneous insertions and deletions rather than another one-vertex repair.",
  "hypothesis": {
    "idea": "A nonuniform expansion of the 32-word may beat the formula at (3,13) or (3,15); the same construction from the diagonal witnesses may do so at (6,7) or (7,8). The respective target sizes are 30, 35, 33, and 46.",
    "why": "Give template vertex i a block of w_i consecutive vertices, blue within blocks, and keep the template colour between blocks. Every increasing red path visits strictly increasing block indices, so a red MC_k would project to a red MC_k in the template. Only blue AP avoidance needs to be searched.",
    "compute": "For each target impose integer weights 0 ≤ w_i ≤ ℓ−1 summing to the target size. For every maximal blue template clique Q impose ∑_{i∈Q} w_i ≤ ℓ−1. Expand a feasible vector and run the left-starting AP recurrence. If it finds an AP_ℓ using d_i vertices of block i, add the cut ∨_{i:d_i>0}(w_i<d_i): every vector dominating d contains that same ordered path. Repeat. For a survivor, report the template and weight vector and independently count both forbidden graphs exactly. Infeasibility excludes only that template and parameter."
  }
}
