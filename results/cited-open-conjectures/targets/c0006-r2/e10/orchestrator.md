{
  "action": "deepen",
  "reason": "At (4,9), the 27-vertex witness rules out downward failure. Combine the two endpoint reductions at N=28: fixing the leftmost blue neighbour of 28 determines its edges to the 25-vertex core, while restoring vertices 1 and 2 remains a 2-SAT problem.",
  "hypothesis": {
    "idea": "Search unrestricted cores C=[3,27]. Let q be the leftmost blue neighbour of 28; q≤17 since its red degree is at most 16. For i in C, normalize i–28 to red exactly when i<q or when i>q starts a blue AP₇ in C.",
    "why": "Any blue AP₉ using 28 begins a,28,b followed by the rest of an AP₇ starting at b. Since q≤a<b, q can replace a. Thus every normalized red edge is forced, and turning the other core-to-28 edges blue cannot create an AP₉. Compute p after normalization, since normalization may change it.",
    "compute": "Encode AP₇ starts on C by interval DP. Check the normalized suffix [3,28] for both forbidden copies, then apply the finite-p 2-SAT extension test with edge 12 blue and edges 1–28 and 2–28 constrained by q. Skip p=28 unless q≤2; the checked p=none refutation still applies. Use symbolic core search rather than enumerating labelled cores. For SAT, output the 28 rows and independently count both forbidden copies. Claim equality only if checked refutations cover every normalized branch."
  }
}
