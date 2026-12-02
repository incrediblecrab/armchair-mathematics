{
  "action": "deepen",
  "reason": "The windows above n=150 leave a gap between the Tracy–Widom region and the linear right tail. A complete-row scan can detect a failure there at any depth, without assuming that the weakest initial inequality is the first to break.",
  "hypothesis": {
    "idea": "An intermediate index with a sharp local minimum of 1−q may lose log-concavity under iteration even if its initial q is not the row maximum.",
    "why": "The exact amplification factor is q′_k/q_k = q_k(1−q_{k−1})(1−q_{k+1})/(1−q_k)². A factor above 1 identifies an inequality that actually weakens; a large q alone does not.",
    "compute": "Use recurrence (35) to build complete exact rows for n=151,…,300 in one batch, then test spaced rows n=384 and 512. Apply zero-padded L in integers until a negative entry appears or the whole nonnegative row meets the factor-3 certificate. Track the largest amplification factor at each depth by integer cross-multiplication, but check signs directly even at zeros. For a hit at (n,k,t), independently rebuild the original LIS counts on [k−t,k+t] and report the exact preceding triple A,B,C and B²−AC<0."
  }
}
