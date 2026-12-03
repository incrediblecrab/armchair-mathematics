[
  {
    "idea": "At (k,ℓ)=(3,11), look for an ordering of a fixed triangle-free red graph on the conjectured 25 vertices.",
    "why": "Use eight vertex types modulo 8, with red edges exactly between types differing by 1, 7, or 4. This graph is triangle-free, and its largest independent set has size 3. With one type occurring four times and the others three times, the largest forced blue clique has size 10. The question is whether interleaving the types can also cap the ordered blue path at 10.",
    "compute": "Search words with those multiplicities by SAT, without requiring equal types to be consecutive. For each candidate, find its longest blue AP by interval DP: start with a blue edge from left to right, then alternately move the left endpoint rightward and the right endpoint leftward along blue edges. For each AP₁₁ found, add a clause requiring at least one of its ten edges to be red.",
    "progress_signal": "A 25-letter word and an independently recomputed maximum blue AP of at most 10 certify R_ord(MC₃,AP₁₁)>25. An UNSAT result excludes only this family."
  },
  {
    "idea": "At (6,6) and (7,7), try repairing only the ends of a colouring based on ordinary edge length.",
    "why": "Set m=ℓ−1 and initially colour ij blue exactly when j−i<m, for i<j. Blue AP edge lengths strictly decrease, so there is no blue APℓ. A red MC_k needs a closing edge of span at least (k−1)m. At the conjectured orders 28 and 39, respectively, only six edges have sufficient span. This identifies exactly where the initial colouring fails.",
    "compute": "Keep the initial colour whenever both endpoints lie outside the first and last m vertices; leave all other edges free. Run SAT with clauses from forbidden copies. Detect a red MC_k by testing each red closing edge for an increasing red path of exactly k−1 edges between its endpoints, not merely a longest path of at least that length.",
    "progress_signal": "A repaired edge list at 28 or 39 vertices, with zero red cycles and zero blue paths verified independently, disproves the corresponding value. A repair only at one fewer vertex supports the predicted lower bound but is not a counterexample."
  },
  {
    "idea": "Test the opposite failure at ℓ=4: the conjecture may be one vertex too high for k=8 or 9.",
    "why": "Blue AP₄ avoidance has an exact local rule. When adding vertex d, every earlier blue neighbour b except the smallest must have no blue edge bc with b<c<d. A violation gives precisely the path a,d,b,c, where a is a smaller blue neighbour of d. This tests all colourings without imposing a template.",
    "compute": "At (k,N)=(8,22), then (9,25), encode that rule and require every increasing k-tuple to have a blue edge among its consecutive pairs or its closing pair. Run proof-producing SAT at these orders, both one below the prediction, and independently check any UNSAT proof against the regenerated clauses.",
    "progress_signal": "A checked UNSAT certificate proves R_ord(MC₈,AP₄)≤22 or R_ord(MC₉,AP₄)≤25, contradicting 23 or 26 respectively. A satisfying colouring instead rules out a downward failure at that pair; a timeout decides nothing."
  }
]
