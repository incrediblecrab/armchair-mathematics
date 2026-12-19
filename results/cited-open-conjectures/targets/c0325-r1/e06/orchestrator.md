{
  "action": "deepen",
  "reason": "The 22 remaining (1,8,9) skeleton pairs are the only open 18-plane cases. A failed cover does not exclude its skeleton; testing cover choices and orientation signs jointly addresses that gap.",
  "hypothesis": {
    "idea": "None of the 22 skeleton pairs admits an all-unsafe cover compatible with a rank-three chirotope.",
    "why": "Every real realization supplies determinant signs satisfying the Grassmann–Plücker relations. Those relations eliminated the smaller parity survivors and can prune many covers at once.",
    "compute": "Build one SAT instance per skeleton pair. Encode owner assignments, mixed-pair exclusivity, and unsafety; make each alternating triple sign zero exactly when its triple is collinear in the chosen cover. For every three-term Grassmann–Plücker relation require either all zeros or both signs. Save checkable UNSAT proofs. For each surviving chirotope, enumerate its region sign masks and test triangular bases up to antipodes for [2][9][10] and unique joins. If a base passes both tests, block only that chirotope, not its cover. If every base fails, seek exact real coordinates and certify niceness from the flats, with a wrong histogram or a failed-join witness for every candidate base."
  }
}
