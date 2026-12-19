[
  {
    "idea": "Repair the endpoints of a gap colouring at (k,ℓ,N)=(10,4,29) and (8,6,38), both exactly at the conjectured threshold.",
    "why": "Put q=ℓ−1 and colour ij blue exactly when j−i<q. A blue APℓ is impossible because its q edge spans strictly decrease but only q−1 blue spans exist. A red MCk needs a closing edge of span at least (k−1)q. There are only three possible closing edges in the first instance and six in the second. This isolates the defect to repair.",
    "compute": "Let U consist of the first and last 2q vertices. Freeze the gap colouring except on edges with both endpoints in U; let SAT recolour those edges, including short ones. For each candidate, detect a red cycle by testing each red ij for an increasing red i-to-j path of exactly k−1 edges. Detect a blue AP by starting at a blue edge (i,j) and alternately moving its left, then right, endpoint strictly inward along blue edges. Add a blocking clause for each witnessed copy.",
    "progress_signal": "A full edge list with zero red MCk and zero blue APℓ disproves the formula. Restricted UNSAT rules out only this endpoint repair, not the parameter pair."
  },
  {
    "idea": "For k=3, search interleaved blow-ups of the eight-vertex triangle-free graph with red differences {3,4,5} modulo 8.",
    "why": "These differences are sum-free modulo 8, so no ordering or repetition of vertex types can create a red triangle. The largest independent set of the base graph has size three. With 5t copies of each type, the largest forced blue clique has 15t vertices, leaving room below the target AP on 16t+1 vertices. The order, not triangle avoidance, is the search variable.",
    "compute": "For t=1,2 take N=40t and ℓ=16t+1, so the conjectured value is exactly N. For each s=1,…,7 and permutation π of 0,…,7 with π₁=0, concatenate eight blocks in π order. Block a is t repetitions of (a,a+s,a,a+s,a), with types reduced modulo 8. Colour by the stated red difference rule. There are only 35,280 layouts per t after fixing the first type by translation. Compute the longest blue AP in each by interval dynamic programming, retaining both choices of which endpoint moves next but starting each path at its lower endpoint.",
    "progress_signal": "Record the minimum longest-path length and its (t,s,π). A value at most 16t gives an explicit counterexample; a larger minimum excludes the entire enumerated family."
  },
  {
    "idea": "Test whether the formula is one vertex too high for even ℓ, using unrestricted colourings at (k,ℓ,N)=(5,6,22) and (4,8,24).",
    "why": "Here the conjectured values are 23 and 25. The paper has no general matching lower construction, and even ℓ is exactly where ceiling and floor differ. Searching only for avoiders at the conjectured value would miss a downward failure.",
    "compute": "Use one Boolean per edge. On every increasing k-tuple require at least one blue edge among its consecutive edges and its closing edge. On every increasing ℓ-tuple require at least one red edge along the rank sequence 1,ℓ,2,ℓ−1,… . Do not add the reflected path or impose reversal symmetry. These direct encodings have fewer than 750,000 clauses each. Run proof-logging SAT and independently check any UNSAT proof against the regenerated CNF.",
    "progress_signal": "Checked UNSAT at 22 or 24 proves Rord≤N and refutes the corresponding prediction. A SAT model instead certifies the conjectured lower bound for that pair; checked UNSAT one vertex higher would then establish equality."
  }
]
