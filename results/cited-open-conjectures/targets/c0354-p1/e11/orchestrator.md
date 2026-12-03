{
  "action": "deepen",
  "reason": "Test slack 15, which also catches any slack-14 violation by adjoining a free coordinate. Two exact starting cases expose different opportunities: tied product optima at (p,q)=(2,2), and a family only two sets below the benchmark at (3,4).",
  "hypothesis": {
    "idea": "A clique containing at most one type with a+b=7 can exceed the best product by combining types from competing product splits.",
    "why": "At (n,p,q)=(19,2,2), no type with a+b=7 is feasible, and splits r=3,4 tie at B=2·93·386=71796. At (22,3,4), split r=3 gives B=2·130·794=206440; deleting its two top types costs exactly one set each.",
    "compute": "Search the exact trace graph first for cliques of weight at least 71797 and 206441, respectively, then cover the remaining zero- and single-top branches for 2≤p≤q≤728. For any hit, output the types, verify every self-pair and distinct pair by the prefix test, and compare the integer weight with every product split. If no hit is found, retain replayable upper certificates and distinguish the q≥729 exclusion, which depends on the earlier layer caps, from independently verified cases."
  }
}
