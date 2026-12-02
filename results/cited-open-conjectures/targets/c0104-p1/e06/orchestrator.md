{
  "action": "deepen",
  "reason": "The rank-7 boundary layer is settled. The step-two column tests at ranks 8 and 10 checked only residue sums: a positive sum can hide a negative coefficient. These families also have many distinct gap-partition parts, so checking their full determinants addresses two gaps in the evidence.",
  "hypothesis": {
    "idea": "Test consecutive rows against shifted staircase columns J=(m,m+2,…,m+2r−2) for a negative individual coefficient, starting with the previously screened shifts m=9,17 and ranks r=8,10.",
    "why": "For these families S grows quadratically in r, so most interior layers are outside the uniform certificates. Recovering every coefficient distinguishes genuine positivity from cancellation within a residue class.",
    "compute": "Set N=max(I)+max(J), S=sum(I)+sum(J), and choose a power of two B>2r!(N+1)^S. Compute det[P_(i+j)(B^(S+1);1,B)] exactly. Its balanced base-B digit at (S+1)k+p is precisely [x^k a^(S−k−p)b^p] of the original minor: homogeneity prevents collisions, and the bound controls signed carries by the absolute Leibniz sum at (1,1,1). Independently re-extract any negative digit by polynomial arithmetic. If all four cases pass, test alternating column spacings 2,3 at the same ranks and shifts."
  }
}
