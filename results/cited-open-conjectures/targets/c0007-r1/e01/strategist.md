[
  {
    "idea": "For k=3, try noncyclic vertex orders of the Andrásfai graph on N=5m vertices, with m=4,7,10 and ℓ=2m+1. The conjectured value is exactly 5m.",
    "why": "Put d=(N+1)/3 and color uv red when (v−u) mod N lies in [d,2d−1]. A red triangle would have three clockwise gaps each at least d, summing to more than N. Thus only the blue path needs testing, and its existence depends on the chosen linear order.",
    "compute": "For each unit a modulo N, split 0,a,…,(N−1)a modulo N into five packets of length m. Enumerate the 5! packet orders and independently reverse each packet. On the resulting positions set P(i,j)=0 for red edges; for blue edges set P(i,j)=1+max({1} ∪ {P(j,h): h strictly between i and j}). Fill by increasing edge span, using row and column maxima for O(N²) per order.",
    "progress_signal": "An order with max_{i<j} P(i,j) ≤ 2m is a counterexample. Save a, the packet permutation, the five reversal bits, and the exact maximum. Taking i<j matters: the paper's path starts at its least vertex."
  },
  {
    "idea": "For ℓ=4, search for short-range blue edges that prevent independent sets in adjacent blocks from combining. Target (k,N)=(8,25) and (9,29), both at the conjectured value.",
    "why": "A blue AP₄ is exactly a<b<c<d with ad, bd, bc blue. If every blue edge has span at most w, every forbidden path fits in a window of w+1 vertices. This makes it cheap to test extra edges between blocks while measuring their global effect on the red clique number.",
    "compute": "Try periods p=7,8 and bandwidth w=10. Use one Boolean for whether (i,i+s) is blue for each (i mod p,s), 1≤s≤w; longer edges are red. Forbid the three-edge pattern in every window. For each SAT model compute a maximum blue-independent set by scanning the order and retaining the last w selection bits. If it contains a k-set S, add the clause requiring a blue pair in S and repeat.",
    "progress_signal": "Save the p-by-w bitmask if its blue independence number is at most k−1. That number and a direct count of zero blue AP₄ quadruples certify the counterexample. UNSAT rules out only the specified period and bandwidth."
  },
  {
    "idea": "Test a failure in the opposite direction: R_ord(K₅,AP₅)=19 rather than 20, or R_ord(K₅,AP₆)=25 rather than 26.",
    "why": "Two red-triangle-free colorings joined by all-red cross edges have no red K₅, and a blue path stays in one copy. For ℓ=5,6 respectively, two copies of a conjecturally extremal triangle-free coloring give 9+9=18 or 12+12=24 vertices. The conjecture requires one additional avoiding vertex in each case.",
    "compute": "Search unrestricted colorings at N=19 and 25. With red-edge Booleans, add an all-negative clause for each 5-set and, for each sorted ℓ-set, a positive clause on just the consecutive edges of its min,max,second-min,second-max,… traversal. Request a checkable UNSAT proof. Separately obtain the 9- or 12-vertex triangle-free avoiding model for the two-copy lower certificate.",
    "progress_signal": "A checked UNSAT proof at N already disproves the formula; the explicit two-copy coloring at N−1 establishes the proposed exact value. A SAT model at N instead supplies the conjectured lower bound for that pair. A timeout gives neither conclusion."
  }
]
