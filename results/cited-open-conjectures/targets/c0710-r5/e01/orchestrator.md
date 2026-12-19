{
  "action": "extremes",
  "reason": "It suffices to test the last N before each new square in the benchmark progression. Any strict win persists to the end of that plateau.",
  "hypothesis": {
    "idea": "A competing residue class may pack k squares into a shorter progression than the first k squares congruent to 1 modulo 24.",
    "why": "For fixed q>0, it suffices to examine blocks of k consecutive nonnegative roots in one square residue class whose first root is less than q. Otherwise subtracting q from every root preserves the residue and strictly decreases the span between the endpoint squares. Negative steps add no cases, by reversal.",
    "compute": "Let r_k be the kth positive integer coprime to 6 and T_k=1+(r_k²-1)/24. Scan 1≤q≤3000 and 5≤k≤128. Group roots in [0,q) by their square modulo q and extend each sorted group periodically by adding q. For each block with endpoints x,y, test L=1+(y²-x²)/q<T_k. A hit gives N=T_k-1, a=x², and at least k squares versus exactly k-1 for the benchmark. Recount directly and flag any certificate that depends on counting zero."
  }
}
