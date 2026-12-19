[
  {
    "idea": "Downward at (k,ℓ)=(7,6): two disjoint red cycles of lengths 6 and 5 may already force MC₇ or AP₆ on 32 vertices, one below C=33.",
    "why": "In any blue-AP₆-free colouring, R(6,6)=28 supplies a red MC₆; deleting it leaves 26 vertices, enough for a disjoint red MC₅ by R(5,6)=23. Every outside vertex must have a blue edge to at least one of the two MC₆ vertices bracketing it cyclically. For the MC₅, at most one cyclic gap can contain a vertex red-adjacent to both ends: insertions in two distinct gaps give MC₇.",
    "compute": "Screen all 462 relative orders of the two cycles on their 11 vertices. Use the surviving orders as cases in one proof-logging SAT instance on 32 vertices, with anchor positions free and both insertion rules enforced. Add forbidden MC₇ and AP₆ clauses from actual increasing tuples as needed.",
    "progress_signal": "A checked UNSAT proof covering every surviving order gives R(7,6)≤32. A verified avoiding mask at 32 rules out this downward hypothesis but does not establish equality."
  },
  {
    "idea": "Upward at (3,89): search orders of a balanced blow-up of the 11-vertex Andrásfai graph at N=C=220.",
    "why": "Take 20 vertices of each type in Z/11, with red differences ±1 and ±4. No sum of two red differences is a red difference, so triangles are impossible in every order. The graph has 8,800 red edges, just above the 8,778 required by AP₈₉ avoidance. This tests a larger scale where the density bound permits a regular template distinct from the pentagon and eight-type examples.",
    "compute": "Partition types 0,…,10 by residue modulo three into three blue cliques. Try all six block orders. Within each block choose ascending or descending type order and a run width w in {1,4,20}; emit w copies of each type in turn and repeat until each occurs 20 times. For all 1,296 words, compute the exact longest left-first blue AP by interval DP, moving alternate endpoints strictly inward.",
    "progress_signal": "A word with maximum at most 88 is an explicit counterexample: publish the word and independently recompute its maximum. If every maximum is at least 89, the minimum over the 1,296 words excludes precisely this order family."
  },
  {
    "idea": "Downward at (11,4): the structure of AP₄-free blue columns may force MC₁₁ already at 31 rather than C=32.",
    "why": "Let f(i) be the least blue right neighbour of i, or infinity if none. In column j, every blue left neighbour except the least must satisfy f(i)=j: otherwise a<i<f(i)<j gives the blue traversal a,j,i,f(i). At N=31 the red-degree bound gives blue minimum degree three, so the last column has at least two vertices joined in red to every vertex strictly between them and 31.",
    "compute": "Encode each column j by all rows with f(i)=j and at most one extra row i with f(i)<j, smaller than every row with f(i)=j. This represents exactly the AP₄-free blue graphs, without fixing any band edges. Use exact-length red reachability to forbid a ten-edge increasing path whose endpoints have a red closing edge; run proof-logging SAT on this single 31-vertex instance.",
    "progress_signal": "Checked UNSAT gives R(11,4)≤31. A SAT mask independently verified against the ordered definitions instead gives R(11,4)=32 using the logged general upper bound, adding another equality to the existing evidence for the conjecture."
  }
]
