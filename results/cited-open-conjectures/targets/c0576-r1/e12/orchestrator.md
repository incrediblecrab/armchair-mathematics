{
  "action": "deepen",
  "reason": "Test AG(3,2) with no translation symmetry. If the tallest plane has height h=a−d, then d=0 forces V=0 and d=1 forces P=0. At d=2, only six line heights can grow, and the exact Euler test is concave in those six variables.",
  "hypothesis": {
    "idea": "Unequal heights on the six lines of the tall plane H could make P negative where the translation-invariant search found P≥0. Test the first possible gap, a−h=2.",
    "why": "For each line e in H, write x_e=b_e and write the heights of the two other planes through e as x_e+k_e1 and x_e+k_e2. Interval nefness gives k_ei≥0 and δ_e=2−k_e1−k_e2≥0. The complementary plane has height at most 2 by disjoint packing. Every transverse line also has height at most 2: at its endpoint p in H, the point-to-plane cut bounds its height by k_ei for a crossing plane containing it and e through p.",
    "compute": "Enumerate the six possible ordered residual pairs per inner line, modulo the stabilizer of H, then branch on the bounded exterior data. Set n_e=1 if either residual is 2, else 0. Binomial expansion gives P=binom(h,2)−Σ_{e⊂H}[binom(x_e,2)+n_e x_e]+Σ_{L⊄H:b_L=2}(1−δ_L). For fixed h and residual data, the last sum is affine in x. Project the interval constraints onto the six x_e and use vertex minima to discard branches with P≥0. Where the rational minimum is negative, test integral heights rather than counting a fractional vertex as a hit. Require V>0, rational witnesses on every interval, and independent Chow and K-ring computations for any candidate."
  }
}
