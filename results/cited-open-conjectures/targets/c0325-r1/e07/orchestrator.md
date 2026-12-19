{
  "action": "deepen",
  "reason": "The first unresolved size is 19 planes. All three block types can be screened by line-multiplicity counts before enumerating incidences. Hirzebruch’s inequality adds a necessary condition for real realizability that the earlier averaged Melchior screen did not use.",
  "hypothesis": {
    "idea": "Every all-unsafe configuration of type (1,7,11), (1,8,10), or (1,9,9) either fails an averaged incidence inequality or has no realizable incidence cover.",
    "why": "Record, for each color, the number of lines through p with k points of that color and the number of k-secants off p for k≥2. Niceness forces each off-p k-secant to have exactly one opposite-color owner. Red-blue pair counting then determines the number of ordinary mixed lines. These counts suffice to compute exact expected line multiplicities after sampling fixed numbers of each color, with or without p.",
    "compute": "Enumerate integer profiles satisfying point and pair counts, requiring at least b off-p red secants and a off-p blue secants for unsafety. For each sample size, average Melchior where rank three is guaranteed. Also average Hirzebruch, t₂+3t₃/4 ≥ n+Σ_{k≥5}(k−4)tₖ, whenever every n-point sample has maximum collinearity at most n−3. Use exact binomial sums and report surviving profile counts by type. Generate incidence covers only for survivors; reject the known eight-point obstruction before full sign search. For any exact real realization, certify niceness and test every three-wall base for a wrong rank histogram or a missing join. Unsafety alone is not a counterexample."
  }
}
