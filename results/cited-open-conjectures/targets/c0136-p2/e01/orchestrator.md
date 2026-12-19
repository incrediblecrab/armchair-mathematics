{
  "action": "team",
  "reason": "An exponent above the prediction needs only one integral as a witness; an exponent below it requires controlling every integral at that genus. Test both directions while checking whether a theorem already settles either one.",
  "hypothesis": {
    "idea": "Prioritize genera just before and at a jump of floor(2g/(p-1)): look for a denominator that gains a factor of p early or fails to gain it at the jump.",
    "why": "The dimension condition gives sum(a_i-1)=3g-3. Thus unordered admissible tuples are exactly the partitions of 3g-3, so a fixed-genus search can certify a deficit rather than merely fail to find a witness.",
    "compute": "1. Enumerate those partitions genus by genus using exact DVV recursion; record the maximum denominator valuation and an attaining tuple for each prime. 2. Independently test for excesses at larger jump boundaries using the exact two-point generating function, retaining any offending coefficient as a reduced fraction. 3. Check the paper and subsequent literature for proved upper or lower bounds, verifying that their denominator invariant agrees with the stated D_g."
  }
}
