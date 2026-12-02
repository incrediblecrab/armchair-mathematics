{
  "action": "extremes",
  "reason": "The fence size is the only parameter, so an exact scan in increasing size tests every candidate in range and identifies the smallest failure if one occurs.",
  "hypothesis": {
    "idea": "Look for a rank k where the colored shadow of γ[k] requires more (k−1)-element faces than γ[k−1] supplies.",
    "why": "This tests the FFK criterion itself. A single strict deficit certifies a counterexample; if none occurs, the exact slacks show which ranks come closest.",
    "compute": "Scan D=2 through 128 initially. Compute Ω_D(M) by alternating prefix and suffix sums of counts indexed by the last letter, for 1≤M≤1+floor((D−2)/2). Use (1.1) to obtain the lower half of h and triangular subtraction in (3.8) to recover γ. Set r=max{j:γ[j]>0}. For every 2≤k≤r, compute the exact minimum shadow of γ[k] from its canonical r-colored binomial expansion and compare it with γ[k−1]. For the first deficit, retain D, k, the γ-vector, and the colored expansion as a reproducible certificate."
  }
}
