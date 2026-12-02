{
  "action": "synth",
  "reason": "Combine the marked-chain integral with a ribbon that turns once. A straight arm can miss an interior region where the marked polynomial is negative; a bent arm can concentrate its weight at any chosen point in (0,1).",
  "hypothesis": {
    "idea": "Some core with exposed top-right cell q has a marked-chain polynomial K_q(x) that is negative on an interior interval, even though its tested moments are positive.",
    "why": "Appending one cell above q in the poset and marking the new tip multiplies K by x: every further straight-arm moment is shifted by one, and those moments determine the polynomial. Reversing strict chains under poset duality exchanges x and 1−x, so appending a cell below the tip instead multiplies K by 1−x. Both runs are realizable: extend the first row right by a≥1 cells, then prepend b singleton rows in the new tip's column, shifting the extended core down and right by b. The resulting linear coefficient is exactly ∫₀¹ x^a(1−x)^b K_q(x) dx.",
    "compute": "Enumerate connected cores by increasing width, starting within the exhaustive width-10 baseline. Compute K_q from the marked strict-chain counts and test its sign on [0,1] exactly by Bernstein subdivision or root isolation. If K_q(u/v)<0 at a rational witness, take a=ru and b=r(v−u). The normalized beta weights concentrate at u/v, so increasing r must eventually give a negative integral. Evaluate it exactly by factorial ratios, record the resulting strict partitions and coefficient, and independently verify the coefficient. Each core with K_q≥0 instead rules out every bent-arm length pair on that core."
  }
}
