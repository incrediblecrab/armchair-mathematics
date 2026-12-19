{
  "action": "deepen",
  "reason": "Genus 22 is the first unresolved genus at 5. The certified bounds through genus 21 make one reduced scan conclusive for excess: if any tuple violates the bound, a violating tuple with the fewest marks must have n ≡ 2 mod 5.",
  "hypothesis": {
    "idea": "Test whether any genus-22 labelled intersection number has reduced denominator divisible by 5¹², one power above the predicted 5¹¹.",
    "why": "Top degree gives Σ(aᵢ−1)=63, so only partitions of 63 with lengths 2, 7, …, 62 need testing. Retain parts equal to 1: the τ₂ reduction is not valid at 5.",
    "compute": "For each retained partition set aᵢ=1+partᵢ, C=24²²·22!·∏(2aᵢ+1)!!, and k=ν₅(C)−11. Use normalized labelled DVV to compute N=CI modulo 5⁵⁷; the length filter applies only to target tuples, not recurrence dependencies. Since k≤56, a nonzero N mod 5ᵏ for k>0 certifies excess. Recompute the first hit as an exact reduced fraction and report its tuple and valuation. If there is no hit, report the genus-wide upper bound and give a tuple with ν₅(I)=−11 before claiming equality."
  }
}
