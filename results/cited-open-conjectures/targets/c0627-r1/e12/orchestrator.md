{
  "action": "extremes",
  "reason": "No counterexample has emerged. The opposite-layer construction with mark (1,1,1) can be ruled out for every invertible upper frame. Change the mark, not the frame, and first identify which marks leave enough targets missing to permit avoidance.",
  "hypothesis": {
    "idea": "At q=9, r=k=4, keep the opposite-layer caps but let the lower mark u range over (Z/9)^3. Rank marks by the number of targets missing from their exact lower 18-term reachable set.",
    "why": "For the original mark and D>(q−5)/2, write s for the sum of a target's three digits. If q<s≤2q, use no marks; if s>2q, use ceil((s−2q)/2) marks; if s≤q and the digits are distinct, use one more mark than the smallest digit. In each case the required origin count is in [0,q−1]. Thus every missing target has s≤q and a repeated digit, giving at most 3q(q+1)/2 possibilities. Upper 2q-term profiles using 0 through 3 origins already give 2q²−1 distinct targets, strictly more for q≥5. The logged density bound handles smaller D without using the mark at all.",
    "compute": "At q=9 only D=3,4 survive the small-D bound. For each u and D, compute lower reachable sets L_j and unframed upper sets V_j for lengths 9j. Discard the mark if |L_2|+|V_2|>729. For survivors, (8,8,0), (8,0,8), (0,8,8) form a basis modulo 9 and all belong to V_2 using two origins. Enumerate invertible frames U by assigning the negatives of their images to distinct holes of L_2. Retain a frame only if L_(4−j) and −U V_j are disjoint for every j=0,…,4. Those five empty intersections certify N_36=0 at length 68; a failure of the 18+18 split alone does not."
  }
}
