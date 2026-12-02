{
  "action": "deepen",
  "reason": "Test the graphic 3-sum with the shared triangle deleted. Keeping the triangle gives a chordal clique sum; deleting it creates induced four-cycles. This changes the contraction lattices while preserving an exact recurrence that avoids enumerating labeled flats.",
  "hypothesis": {
    "idea": "Search the cycle matroids of (K_a ⊔ K_b) ∨ I_t, where I_t is an independent set and ∨ adds every edge between the two sides. At t=3 this is the triangle-deleted 3-sum of K_{a+3} and K_{b+3}. Vary the clique imbalance and separator size independently.",
    "why": "After contracting any flat and simplifying, the graph has the same form with an additional universal clique K_u. A connected partition block meeting both sides, or containing a universal vertex, contracts to a universal vertex. Every other block lies in one private clique or is a singleton of I_t. Thus four integer counts suffice throughout the recurrence.",
    "compute": "Memoize the W top-column recurrence on (a,b,t,u), weighting each target by its number of labeled connected partitions. For target (i,j,s,v), that multiplicity is a!b!t!u! times [A^a B^b T^t U^u] of (e^A−1)^i(e^B−1)^j T^s D^v/(i!j!s!v!), where D=(e^U−1)e^{A+B+T}+(e^T−1)(e^{A+B}−1). Start at u=0. Sweep by increasing rank, including a=1, a=b, and t comparable to a+b rather than fixing t=3. Use exact square-free Sturm counts on G. For any deficit, report (a,b,t), rebuild its connected-partition lattice independently, and certify H* directly from the twisted characteristic kernel."
  }
}
