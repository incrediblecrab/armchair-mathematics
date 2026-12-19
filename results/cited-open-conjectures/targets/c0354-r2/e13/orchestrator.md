{
  "action": "deepen",
  "reason": "The odd-slack one-top case has an exact reduction: only one boundary layer can violate the union condition. This gives a smaller search than the full slack-9 graph and applies at every odd slack.",
  "hypothesis": {
    "idea": "Test whether a non-star intersecting family on the boundary of a one-top rectangle can beat the best product. Write s=2m+1, choose x+y=m, and take a top with trace [2x]; the other orientation follows by complementation and reversal. Split into blocks of sizes a=p+2x and b=q+2y+1, and put k=y+1. Compatibility with the top permits at most x holes H in the first block and at most k ones S in the second.",
    "why": "The first block guarantees p common ones. Every set with |S|<k is safe to include. Two boundary sets with |S|=|S'|=k violate q-union exactly when both H∩H' and S∩S' are empty. Thus the remaining problem is ordinary intersection among the sets H∪S. A star on the second block recovers a product, but fixing that star in advance could miss a gain.",
    "compute": "Let W=sum_{h=0}^x binom(a,h), L=sum_{j=0}^{k-1} binom(b,j), and D=binom(b,k). The bulk contributes WL. At fixed hole rank h, the uniform direct-product EKR bound gives at most D binom(a,h) max(h/a,k/b) boundary sets. Discard parameters where WL plus the sum of these bounds is at most the exact product maximum M; in particular this closes k/b>=x/a. Start at slack 9, prioritizing surviving product ties. On survivors optimize the boundary jointly across hole ranks, shifting within each block but not assuming whole ranks or stars. For any gain, return explicit generators, verify every boundary pair by the disjointness test, and certify WL+|boundary|>M in integers."
  }
}
