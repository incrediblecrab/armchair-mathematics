{
  "action": "deepen",
  "reason": "The exclusions through k=11 align the two apex layers. Reversing one shadow tests a different family and makes both end layers fully determined, so the first parity filter is linear rather than quadratic.",
  "hypothesis": {
    "idea": "Search for a counterexample with (x,y)-shadow A₁ and (z,1−y)-shadow Aₖ, starting at k=1. Do not impose symmetry, even when k=1.",
    "why": "Write L,M,R,T for the (x,z) masks at y=−1,0,1,2. In L the z-coordinate is fixed by the second apex; in T the x-coordinate is fixed by the first. Thus L and T are prescribed. For a horizontal displacement d with at least one odd coordinate, a line of slope d/2 per unit y can meet only layers (L,R) or (M,T), and contains at most two points. Each occupied pair therefore contributes exactly one to the line deficit.",
    "compute": "With P_U the Laurent indicator polynomial of U over F₂, set every coefficient outside 2ℤ² of P_{−L}P_R + P_{−M}P_T to zero. Row-reduce these linear equations in the M,R bits together with even |S|. Enforce both prescribed shadows on the surviving masks. For each candidate, check generic count, every single-secant occupied-line count, and every nonzero cross-product normal using exact integers. Use an odd witness to constrain the next solve: at its normal require even parity of the number of occupied levels, not merely a different mask. Return explicit coordinates and the complete certificate if a candidate survives; otherwise record exactly which k were exhausted."
  }
}
