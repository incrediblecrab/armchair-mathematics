{
  "action": "deepen",
  "reason": "The high-rank search tested only four low x-layers. Near a=0, an exact factorization makes it cheap to test every x-degree, including the untested interior, for minors with a large column gap.",
  "hypothesis": {
    "idea": "Test whether concentrating a gap near either end of the column list produces a negative coefficient in one of the first four a-layers at high rank.",
    "why": "Set b=1, take consecutive rows, and write C_p(x)=[a^p]D. At a=0, P_n=(x)_n (rising factorial), so unperturbed column j has common factor (x)_{K_j}. A term contributing to C_p perturbs at most p columns. Since these factors divide one another, F_p=∏_{j=0}^{r-p-1}(x)_{K_j} divides C_p. The known x-degree bound S−R=ΣK_j then gives deg(C_p/F_p)≤Σ_{j=r-p}^{r-1}K_j. Thus only the largest p indices determine the interpolation cost.",
    "compute": "Use 12 sandbox runs for r=12,16,20,24; K_j=s+j+g·1_{j≥k}, with s=0,1, g=r,2r, and k=1,⌊r/2⌋,r−1. Evaluate each determinant modulo a⁵ at positive integer x. For p=1,…,4, divide by F_p(x), interpolate the quotient exactly using the degree bound, then multiply F_p back before checking signs. For any negative [x^u]C_p, independently recompute [x^u a^p b^(S−u−p)]D directly from (8.1) at the explicit indices."
  }
}
