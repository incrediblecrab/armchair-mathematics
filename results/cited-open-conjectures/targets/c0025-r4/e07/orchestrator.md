{
  "action": "deepen",
  "reason": "PSU₄(3) is the first group beyond the exhaustive order cutoff. The last round did not test it, and its order of 3,265,920 makes a direct computation feasible without TomLib.",
  "hypothesis": {
    "idea": "Test whether any maximal coset action of G = PSU₄(3) falls below 89/325.",
    "why": "Every proper stabilizer lies in a maximal subgroup. An exact minimum over the maximal actions therefore settles every transitive action of this group.",
    "compute": "Start with the ATLAS maximal-subgroup list for U4(3), retaining distinct embedding classes. For each H, use a verified class fusion to identify the G-classes meeting H. If fusion data are missing or ambiguous, construct G on the 280 isotropic points over F₉, obtain maximal-subgroup representatives, and match their class representatives by conjugacy in G. Sum the sizes of the missed classes to get D. Report the degree and D for every row, and give the missed class sizes for the minimum. The strict counterexample test is 325D < 89·3265920; equality does not count."
  }
}
