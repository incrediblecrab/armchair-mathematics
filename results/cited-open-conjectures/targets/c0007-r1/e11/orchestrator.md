{
  "action": "team",
  "reason": "Split the decisive 25-vertex search into three exhaustive cases. Every avoider has a blue-degree-six vertex x. At most 15 vertices have blue degree at least eight, since the degree sum is at most 180 and the minimum degree is six. Thus x has a red neighbour y of blue degree six or seven. Their common red neighbourhood is large enough to use the existing exact catalogues.",
  "hypothesis": {
    "idea": "Choose such a red pair x,y maximizing the size s of its common red neighbourhood S. Test s=12, 11, and 10 in parallel at both remaining edge budgets.",
    "why": "If y has blue degree q and x,y have t common blue neighbours, then s=23−6−q+t=17−q+t. A red triangle in S would complete a red K₅ with x,y, so s≤12. The exhaustive (q,t) profiles are (6,1) or (7,2) for s=12; (6,0) or (7,1) for s=11; and (7,0) for s=10. In the last branch, maximality forces all degree-six vertices to form a blue clique, and every degree-seven red neighbour of x is red to every blue neighbour of x.",
    "compute": "Pin S from the ordered catalogue of its size. Outside S and the anchors, assign 6−t vertices blue only to x, q−t blue only to y, and t blue to both. Enumerate interleavings preserving S’s order, allowing either anchor order. Enforce the exact 89/90 blue-edge budget, maximality of s, and the red-K₅ and blue-AP₆ constraints. Verify any full mask by direct subset enumeration. Only checked exclusions covering all three branches would certify R_ord(K₅,AP₆)=25<26; a 25-vertex witness instead confirms this instance."
  }
}
