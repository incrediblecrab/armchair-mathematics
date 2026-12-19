{
  "action": "deepen",
  "reason": "At q=4, k=r=17, the threshold is 119. Any 115 terms contain a 64-term zero sum: lifting to C₄¹⁷ × C₆₄ gives Davenport constant 115, and 64 is the only positive multiple of 64 below 116. The sampled width-three family therefore has a forced starting point just four terms short of a witness.",
  "hypothesis": {
    "idea": "Every threshold-length rank-17 width-three sequence admits a short exchange that enlarges a 64-term zero sum to 68 terms.",
    "why": "Fix a 64-term zero sum A and let B be the remaining 55 terms. A 68-term witness exists exactly when some x terms of A have the same group sum as x+4 terms of B, for 0≤x≤51. The common sum need not be zero.",
    "compute": "Search over splits into A and B that avoid equal-sum exchanges, starting with x=0,1,2 and increasing the cutoff. Infeasibility rules out the family. For any surviving split, test its sequence by unrestricted indexed subset DP at length 68, including all five low terms. Report a counterexample only with explicit capacities and an exact zero count."
  }
}
