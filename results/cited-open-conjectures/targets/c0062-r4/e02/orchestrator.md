{
  "action": "deepen",
  "reason": "The 19 degree-eight numerators already computed can test every interior degree without another basis conversion. Positivity one step from each breakpoint does not rule out a dip farther inside.",
  "hypothesis": {
    "idea": "A missed negative coefficient may occur at a degree d between successive breakpoints Ak+b, with d growing proportionally to k.",
    "why": "On each such region the active binomial summands are fixed, so the coefficient is an explicit polynomial P(k,d) of degree at most seven. Its interior sign can be tested directly.",
    "compute": "For k<K, scan every degree through the last breakpoint; beyond it the coefficient is zero by polynomiality. For k≥K, use exact real polynomial inequalities to locate regions where P(k,d)<0, including breakpoint lines. Test for integer witnesses there, prioritizing rational interior slopes d/k where the leading term is negative. Verify any witness (λ,μ,k,d) by an independent Hall–Littlewood basis conversion and report the exact coefficient. A negative value at nonintegral parameters alone does not count."
  }
}
