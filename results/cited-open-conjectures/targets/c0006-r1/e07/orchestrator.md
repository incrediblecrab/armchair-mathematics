{
  "action": "deepen",
  "reason": "At (5,6), a verified 22-vertex avoider leaves one decisive instance: an avoider on 23 vertices refutes the conjecture, while checked unrestricted UNSAT proves equality. Both forbidden patterns split at the middle, allowing a compact exact search.",
  "hypothesis": {
    "idea": "Search for a 23-vertex avoider with all 253 edge colours free. Use the 22-vertex witness only as a branching hint.",
    "why": "A red MC₅ exists exactly when some red ij has an i<h<j with increasing red two-edge paths from i to h and from h to j. A blue AP₆ exists exactly when some blue be has both an outer witness a<b<e<f with af,bf blue and an inner witness b<c<d<e with ce,cd blue. The witnesses combine into the required traversal a,f,b,e,c,d.",
    "compute": "Encode the two-edge reachability and inner/outer witness flags with shared Boolean variables, then forbid the two obstructions for every eligible middle vertex or edge. For SAT, publish the colouring and independently count forbidden copies over all 33,649 five-tuples and 100,947 six-tuples. For UNSAT, independently verify the proof trace."
  }
}
