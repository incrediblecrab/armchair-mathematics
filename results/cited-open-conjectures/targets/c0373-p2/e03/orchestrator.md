{
  "action": "deepen",
  "reason": "The exact rows through n=1030 favor the conjecture. The nearly doubling stopping depths make another right-tail transition a poor failure signal. A different test is whether the limiting LIS density loses log-concavity under repeated iteration.",
  "hypothesis": {
    "idea": "Near k=2√n+s·n^(1/6), a high iterate of the Tracy–Widom GUE density may predict a negative entry beyond the certified rows.",
    "why": "On a mesh of width h, Lf/h² tends to f²c, where c=−(log f)″. Starting with f equal to the limiting density, successive curvatures therefore obey c_{j+1}=2c_j−(log c_j)″ while c_j>0. A first negative c_j predicts failure at depth j+1 and identifies where to look; it is not itself a counterexample.",
    "compute": "Use high-precision Taylor jets from Painlevé II to scan −12≤s≤32 through j=16, refining near the first sign change. If a negative interval appears, screen finite mesh widths h=n^(−1/6) using CDF differences F₂(s)−F₂(s−h). At promising integers n>1030 and k≈2√n+s·n^(1/6), rebuild the exact counts on [k−j−1,k+j+1] by Gessel–Toda and apply L exactly j+1 times. Report a counterexample only if the resulting central integer is negative."
  }
}
