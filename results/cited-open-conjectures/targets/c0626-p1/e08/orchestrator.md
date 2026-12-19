{
  "action": "deepen",
  "reason": "Nine odd multiplicities is the first unresolved case in C₃⁷. A stronger pruning rule applies before all nine singletons are chosen: a disjoint zero triple and zero six already force a 15-term zero sum.",
  "hypothesis": {
    "idea": "Test exhaustively whether any S=U²W with ten indexed pairs and nine distinct singletons avoids length 15. Use the two copies of U separately to detect forbidden disjoint blocks.",
    "why": "After removing disjoint zero blocks of lengths 3 and 6, lift 17 of the remaining 20 terms to (g,1) in C₃⁸. Since D(C₃⁸)=17, they contain a zero block of length 3, 6, 9, 12 or 15. Every length except 3 completes 15 using the removed blocks. In the 3 case, the blocks 3,3,6 realize every multiple of 3 through 12, and exactly 17 terms remain for a second lift.",
    "compute": "Enumerate ten-pair cores up to affine equivalence, allowing repeated values and overlap with W. Precompute the fixed-length sumsets of one copy of U. Reject a singleton prefix if disjoint subsets A,B of it can be completed using separate copies of U to zero blocks of lengths 3 and 6, or 3 and 3. For each remaining core and total h, enforce −ΣB∉R₁₅₋ⱼ and h−ΣB∉R₁₄₋ⱼ for every singleton subset B of size j≤4, where Rᵢ is the i-term sumset of U². Require ΣW=h−2ΣU; then these tests cover all larger subsets by complementation. For any survivor, output its 29 terms and independently compute the exact indexed N₁₅ by summing weighted pair coefficients over all 512 singleton subsets."
  }
}
