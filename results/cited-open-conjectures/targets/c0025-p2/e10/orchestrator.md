{
  "action": "deepen",
  "reason": "The Co₃ scan stopped at a character-table validation failure, not a mathematical exclusion. Its faithful 276-point representation lets us bypass that table and test maximal stabilizers even when their permutation characters have repeated constituents.",
  "hypothesis": {
    "idea": "Test every maximal subgroup H of Co₃ for δ(Co₃/H) < 89/325, using the 276-point action as a computational model, not as the only action being tested.",
    "why": "A Co₃-class fixes a coset of H exactly when it contains an H-class representative. This requires only conjugacy and centralizer computations in one permutation group, not a table of marks or a character decomposition.",
    "compute": "Construct Co₃ from standard ATLAS generators and each available maximal H from its generator words; verify subgroup indices against the maximal-subgroup list. Enumerate classes of G and H and check that their sizes sum to the respective group orders. Map H-class representatives to G-classes, using cycle shape only as a filter and exact G-conjugacy for collisions. Sum the sizes D of unhit G-classes and test 325D < 89|G|. Retain the stabilizer words, omitted class representatives and centralizer orders for the minimum; identify any untested maximal explicitly."
  }
}
