{
  "action": "deepen",
  "reason": "At n=8248–8251, the factorization 8248=8·1031 ties central bits to known end bits without assuming reflection symmetry. On all four rows it leaves exactly 26 unknown bits in the first central join, small enough for an exhaustive 13+13 split.",
  "hypothesis": {
    "idea": "Use the order-8248 difference to seed the unrestricted joins, prioritizing the odd rows 8249 and 8251 where the central-block closure bound is available.",
    "why": "Deficit at least four forces this difference to vanish at every shift 0≤s≤n−8248. Put b_j=F(s+1031j). Modulo 1031 the difference reduces to Σ_j(−1)^j C(8,j)b_j. Its absolute value is at most 128, so it vanishes over the integers. Reduction modulo 4 forces b_0=b_4=b_8=z; modulo 8 then gives b_2=b_6=y. The remaining equation is 9z+7y=b_1+b_7+7(b_3+b_5), forcing b_1=b_7=z and b_3+b_5=z+y.",
    "compute": "For each surviving 8147 end assignment, retain all these ties. Set m=n−3 and r=m−2·4111. Modulo 4111 the four W_s involve known ends and the central block F(4111),…,F(4111+r+3). The ties fix n−8248+1 of its r+4 bits, leaving 26. Join two 13-bit halves on all four residues; retain every match with its end assignment. Extend with 4099, 4093, 4091 and 4079 before retrying 8123. On odd rows apply the exact closure bound if a sufficient central zero block is forced. Count a counterexample only for a complete nonconstant profile with all four integer W_s exactly zero."
  }
}
