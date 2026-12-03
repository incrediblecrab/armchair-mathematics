[
  {
    "idea": "For a=2, look for an even-index plateau in the larger Gaussian polynomial.",
    "why": "Write G(r,s)=[r+s choose r]_q and D=G(b,c)−G(a,d). Both terms are symmetric about bc/2, and D has constant term zero. Thus a drop on the left half disproves unimodality; without one, both claimed properties hold. For a=2 and k≤d=bc/2, the coefficient of G(2,d) rises by one at even k and by zero at odd k. Only an even-index plateau of G(b,c) can cause a drop.",
    "compute": "Order b≤c. Expand the defining product through degree bc/2 for b=3,4 and b≤c≤600 with bc even. For b≥5, test the nine exceptional rectangles listed by Pak–Panova in the second paper; strict unimodality excludes every other such rectangle. Compare coefficients at k−1 and k for even k.",
    "progress_signal": "Equal coefficients of G(b,c) at k−1 and k give the certificate (2,b,c,bc/2,k) with D_k−D_{k−1}=−1. Parity matters: the supplied 3×8 plateau ends at k=11, and for (2,3,8,12) it gives D_10=D_11=6, not a counterexample."
  },
  {
    "idea": "For the closest unequal widths at a=3, test whether a residue class produces a dip within 12 ranks of the midpoint.",
    "why": "The whole b=4 family is (3,4,3t,4t), t≥2. Near its midpoint k=6t, the four-row gain can vanish: at t=2 and k=11 both Gaussians have zero gain. The question is whether changing t makes the three-row gain larger at the same distance from the midpoint.",
    "compute": "Set k=6t−h for 0≤h≤12, retaining k≥1. Let H_r(n)=[q^n]1/∏_{i=2}^r(1−q^i), zero for n<0. The defining products give D_k−D_{k−1}=H_4(k)−H_3(k)−Σ_{i=1}^4 H_4(k−3t−i)+Σ_{i=1}^3 H_3(k−4t−i); no pair of numerator factors contributes by degree 6t. Check t<8 directly. For t≥8 all arguments are nonnegative, and for fixed h and t mod 12 the expression is a polynomial of degree at most two. Recover it from three exact values and check its sign on the integer ray.",
    "progress_signal": "A negative value gives an explicit t, k and exact drop. If all 13×12 residue polynomials and the small cases are nonnegative, this excludes the entire midpoint window for every t, not just for sampled rectangles."
  },
  {
    "idea": "For a=3 and b≥5, look for an interior rank where the larger Gaussian rises strictly, but not enough.",
    "why": "At k=6j≤d, the gain of G(3,d) is exactly j+1: it counts solutions of 2u+3v=6j. For c<6j≤d, the width restriction already affects G(b,c) but not G(3,d). Ranks near d therefore test a failure that a plateau search would miss.",
    "compute": "Scan 5≤b≤24 and b≤c≤240 with 3 dividing bc; set d=bc/3. Expand (1−q)G(b,c) from the defining product through degree d using integer arithmetic. At every multiple k=6j in (c,d], compare its coefficient B with j+1, starting at the largest such k.",
    "progress_signal": "Report (3,b,c,d,k), B and j+1 if B<j+1: the certified drop is B−(j+1), even when B is positive. Equality is not a failure. A clean scan supports the cited theorem. The a=1 case needs no search: subtracting G(1,bc) lowers every coefficient by one, preserving unimodality and leaving the endpoints zero."
  }
]
