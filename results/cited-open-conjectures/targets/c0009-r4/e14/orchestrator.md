{
  "action": "deepen",
  "reason": "The 17-addition exclusion applies to the original linear cut of the 40-vertex seed. Rotating the seed preserves every blue perimeter but changes which red paths must be broken. Rotation alone cannot work because the red 10-clique survives; choosing the cut and repairing the clique jointly remains untested.",
  "hypothesis": {
    "idea": "At (a,b)=(10,5), a different cut of the five-block seed admits an avoiding edge repair with at most 18 blue additions.",
    "why": "One set of blue-cycle constraints serves all 40 cuts. The degree bound requires at least 496 blue edges, so a repair with A additions can delete at most A+11 seed-blue edges without excluding a witness.",
    "compute": "Search the 40 cuts jointly with an exactly-one cut selector. Require a blue addition inside Q and forbid every blue five-perimeter. For each proposed repair and selected cut, use interval DP to find a red path in either orientation. If found, require at least one of its nine edges to be blue for every cut in the same gap between consecutive path vertices, since each such cut induces the same order on the path. On success, output the relabeled blue edge set and independently compute the exact counts (I,R,C); only (0,0,0) at 40 is a counterexample. Infeasibility excludes only this repair family."
  }
}
