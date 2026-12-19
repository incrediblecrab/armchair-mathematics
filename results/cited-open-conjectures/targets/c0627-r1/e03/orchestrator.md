{
  "action": "extremes",
  "reason": "A sharper modulus-eight bound could settle the entire capped q=16 A×A family at once. If M has total 186, then B=floor(M/2) has total at least 81, or at least 85 on 17 cells. Any 48-term witness in B doubles to a 96-term witness in M.",
  "hypothesis": {
    "idea": "Every 5×5 cap matrix B with entries at most 7 and total 81 admits a 48-term zero sum modulo 8. Test the 17-cell version at total 85 first; it would close the unfinished support size.",
    "why": "It suffices to test each threshold exactly: a larger profile can be trimmed to it. Even a failure at 81 gives a narrow lead rather than a false counterexample: such a B has only 25 possible lifts of total 186, since exactly 24 cells must be odd.",
    "compute": "Search for B at each threshold using the exact margin-and-flow test. Each feasible selection W rules out every B≥W entrywise; retain these constraints across the search. If a witness-free B is found, test its lifts 2B+O with O binary and |O|=186−2|B|. Report a counterexample only for an explicit lift with a violated Hall cut for every admissible modulus-16 margin pair, certifying that its indexed count is zero."
  }
}
