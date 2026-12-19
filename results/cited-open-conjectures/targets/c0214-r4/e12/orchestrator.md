{
  "action": "deepen",
  "reason": "The evidence favors positivity. A remaining test is a ribbon two cells wide: a one-cell ribbon transmits only one boundary value, whereas a strip containing a 2×2 square transmits an ordered pair. The existing all-length tip-density certificate does not settle this case.",
  "hypothesis": {
    "idea": "Test two-cell-wide strips with independently variable east and north lengths. Start with a connected core λ=(b,b−1,λ₃,…) and μ₁≤b−2. For e,h≥2 put s=b+e and take λ′=(s+h,…,s+1,s,s−1,λ₃,…) and μ′=(s+h−2,…,s−1,μ₁,μ₂,…), with exactly h prepended parts in each partition.",
    "why": "The east arm extends the first two rows; the north arm adds h rows occupying the last two columns. Varying both lengths tests whether the interaction of two boundary values at the turn can produce a negative slope, without using cancellation between summands as a proxy.",
    "compute": "Prioritize cores with multiple diagonal cells and irregular boundaries. Compute exact filling counts by transferring ordered column pairs east: the new count at i≤j is the sum of old counts at a≤i, b≤j. Keep the last two top-row values at the turn, then transfer ordered row pairs north with reversed inequalities. Search balanced and strongly unequal arm lengths beyond width 14. For any negative slope, independently compute the complete strict-chain vector c_k and certify the sign by Σ_{k≥1}(−1)^{k−1}c_k/k for the explicit λ′/μ′."
  }
}
