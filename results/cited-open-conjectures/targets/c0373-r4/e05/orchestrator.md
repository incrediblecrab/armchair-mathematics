{
  "action": "deepen",
  "reason": "The untested rows between n=512 and n=768 contain a stopping-order transition. Checking every site there can detect a failure away from the predicted peak and test a bound that does not assume the maximizer stays put.",
  "hypothesis": {
    "idea": "For LIS rows, while 1/3 < M_r < 1, the global maximum ratio satisfies M_{r+1} ≤ M_r(1+M_r)/2.",
    "why": "The observed peak decays roughly by squaring. This weaker bound would still force M_r below 1/3 in finitely many steps: its gap from 1 would grow by a factor of at least 1+M_r/2 > 7/6 per step.",
    "compute": "Scan complete rows for n=513,…,767 using exact Toda counts and outward-rounded ratio iteration. Check the bound at every order until the whole-row 1/3 certificate applies; resolve ambiguous comparisons by exact arithmetic. If the bound fails, record the maximizing site and continue: only a negative L entry refutes the conjecture. For such an entry, report (n,k,r) and the three exact predecessor integers."
  }
}
