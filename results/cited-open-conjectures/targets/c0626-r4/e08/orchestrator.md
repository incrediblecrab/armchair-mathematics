{
  "action": "deepen",
  "reason": "The 736 length-21 prefixes cannot extend to counterexamples in C₂⊕C₄³, but they can seed a test in G=C₂²⊕C₄³. Here D(G)=12 and exp(G)=4, so a length-23 sequence with N₁₂=0 would refute the conjecture at k=3.",
  "hypothesis": {
    "idea": "Take an avoiding lift S of a surviving prefix in H=C₂⊕C₄³, append two terms x,y in H, and assign all 23 terms a new binary coordinate. First test whether the indexed 10-term sums of S miss any a∈H.",
    "why": "A missing a gives an immediate construction: choose x+y=−a, label both new terms 1, and label all old terms 0. A 12-term zero sum must use neither new term or both. The first case contradicts avoidance in S; the second requires a 10-term sum equal to a.",
    "compute": "Enumerate the normalized triple-constant avoiding lifts of the 736 prefixes. If all 10-sums occur, test each unordered x,y by binary linear consistency. Write B_j(b) for the incidence vectors of indexed j-subsets of S summing to b. For old labels h and new labels u,v, impose w·h+u=1 on B₁₁(−x), w·h+v=1 on B₁₁(−y), and w·h+u+v=1 on B₁₀(−x−y). These are all constraints because S avoids 12. Cache each bucket by one representative and a basis of its differences. For any solution, output the explicit 23 terms and independently compute the exact indexed count N₁₂ by subset DP."
  }
}
