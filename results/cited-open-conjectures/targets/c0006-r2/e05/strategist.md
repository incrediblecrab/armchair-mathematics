[
  {
    "idea": "Test for a downward counterexample at (3,12) by anchoring a blue 11-clique that every 27-vertex avoiding colouring must contain.",
    "why": "The peeling bound forces at least 136 red edges, so some vertex v has red degree at least 11. Triangle-freeness makes its red neighbourhood S blue, so its degree is exactly 11. For every x outside S, insert x into the sorted 12-set S∪{x}. All prescribed AP₁₂ edges not incident to x are already blue: one of the one or two AP₁₂ edges incident to x must therefore be red.",
    "compute": "Encode v with a selector over all 27 positions and encode its 11 neighbours in increasing order. Impose the insertion constraints for every outsider, all red-triangle clauses, and add ordinary blue-AP₁₂ clauses whenever an exact path search finds a violation. Do not fix the positions of S or identify reflected orders.",
    "progress_signal": "A checked UNSAT proof for the complete selector encoding gives R≤27<28: the degree argument guarantees coverage of every colouring. Conversely, a model with both copy counts zero proves R=28 using the logged upper bound."
  },
  {
    "idea": "Test for an upward counterexample at (4,9) by redistributing vertices of the 24-vertex (4,8) parent rather than extending it at an endpoint.",
    "why": "Replace each parent vertex i by mᵢ consecutive blue twins, inheriting all colours between distinct classes. A red MC₄ must use four distinct classes and hence project to a red MC₄ in the parent. Only the blue path needs searching; deleting one class allows five others to grow.",
    "compute": "At N=T=28, enumerate mᵢ∈{0,1,2} with at most one zero and sum 28. There are exactly C(24,4)+24·C(23,5)=818,202 vectors. For each, compute the longest blue AP by interval DP: start on a blue outer edge from left to right, then alternately move the left and right endpoints strictly inward along blue edges.",
    "progress_signal": "A maximum of at most 8 identifies a witness. Publish its multiplicity vector, verify zero blue AP₉ on all sorted nine-sets and verify ΣAᵢⱼ(A³)ᵢⱼ=0 on the expanded matrix. If every maximum is at least 9, only this inflation family is excluded."
  },
  {
    "idea": "Test whether repairing only the linear-order cut of a cyclic colouring gives an upward counterexample at (9,5) or (10,5), on 34 or 38 vertices respectively.",
    "why": "At N=4k−2, start with blue exactly at cyclic distances 1, 2 and 3. A red MCₖ would need k clockwise gaps of at least 4, exceeding N. Conversely, the outer edge of a blue ordered AP₅ has linear span at least 4, so it must cross the cut at cyclic distance at most 3. This locates every initial blue obstruction without imposing a threshold rule on the repair.",
    "compute": "Let U be the first eight and last eight vertices. Free all 120 edges within U and freeze the rest. Enumerate sorted five-sets for the blue clauses. For red clauses enumerate at most 2¹⁶ subsets S of U: in cyclic order U is one interval, so a cycle using S and k−|S|>0 middle vertices consists of the chain on S plus a frozen return path through exactly that many middle vertices. Precompute return-path existence by endpoint and length; when it exists, forbid the all-red chain. Check cycles wholly inside or outside U separately.",
    "progress_signal": "A SAT model specifies the entire repair in 120 bits. Independently count blue AP₅ on sorted five-sets and red cycles by ΣAᵢⱼ(A^(k−1))ᵢⱼ. Two zeros refute the conjecture; UNSAT excludes only repairs on this boundary set."
  }
]
