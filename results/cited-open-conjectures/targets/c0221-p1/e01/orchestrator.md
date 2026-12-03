{
  "action": "team",
  "reason": "A strict rank increase in one multidegree and one column-residue block is enough: every other block also has formal rank at least its rank at zero. This gives a targeted search and a short exact certificate.",
  "hypothesis": {
    "idea": "Prioritize unequal column residues for m>1. A diagonal basis change removes q from every order-m operator simultaneously, but it leaves unequal weights in the order-2m equations.",
    "why": "On divided powers, lowering a column from total s+m to s has coefficient 1+qs. Rescaling each column by factors satisfying t_{s+m}/t_s=1/(1+qs) normalizes that coefficient to 1. Lowering from s+2m to s then has coefficient 1/(1+q(s+m)). In total degree sum(r_j)+2m, the surviving weight depends only on the target column residue r_j, isolating the first possible rank discrepancy in that block.",
    "compute": "Test three directions in parallel: (1) n=3, ell=2 or 3, m=2,3,4 with unequal residues in that first possible degree; (2) n=3,4, ell=2 at the next excess degree 3m, where order-m, 2m and 3m equations interact; (3) m=1, n=4,5 in mixed row degrees as an independent control. Stack all positive admissible operators. For any hit, give the parameters, exact rational rank R at q=0, and a specified (R+1)-minor nonzero modulo a prime at q=1. That minor proves a rank increase for formal q, not merely a numerical discrepancy."
  }
}
