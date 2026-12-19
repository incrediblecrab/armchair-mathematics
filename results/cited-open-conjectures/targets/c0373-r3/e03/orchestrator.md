{
  "action": "deepen",
  "reason": "Every row through n=144 is settled at all depths. The right shoulder delayed certification, but its minimum ratio increased from 1.919 to 3.682 in one step. That supports the conjecture there without justifying a shoulder-only search.",
  "hypothesis": {
    "idea": "Test whether any complete row for 145≤n≤256 develops a negative entry before reaching the invariant ratio bound.",
    "why": "This interval starts at the first unresolved row and extends past twice n=98, where the certificate first required depth five. It tests whether a further delay remains benign without assuming which index is weakest.",
    "compute": "Budget up to 16 runs. Batch the exact Toda coefficient computation through n=256, starting at degree 512, and check each reconstructed row sums to n!. Apply the zero-padded L at every index until an entry is negative or the exact whole-row R test passes. For a negative, report (n,k,r) and the three exact entries (u,v,w) of L^(r−1)P_n giving v²−uw<0; independently recompute their dependency window from Gessel determinants. Otherwise report the certified range and the first n at each new certificate depth."
  }
}
