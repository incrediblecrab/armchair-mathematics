{
  "action": "deepen",
  "reason": "A nonzero labeling has exactly 4 red mutations over its least period, versus the predicted 6. The labeling is nongeneric, so this tests the statement as quoted, not a generic-only version.",
  "hypothesis": {
    "idea": "Use A₂ ⊗ A₁, with the A₂ edge in the Γ-direction. In (black, white) order take λ = (−1, 0). Here n = 2 and hΓ = 3.",
    "why": "The Δ-sum is always 0, so a mutation is red exactly when the other vertex has positive value. A zero gives a tie, which is neither red nor blue under the quoted strict rule.",
    "compute": "The initial data b(1) = −1, w(0) = 0 give b(−1) = 1 by (2.2). Starting at (b(−1), w(0)) = (1,0), apply b′ = max(w,0) − b, then w′ = max(b′,0) − w. The cycle is (1,0) → (−1,0) → (1,1) → (0,−1) → (0,1) → (1,0). The five states are distinct, so the least period is 5 belt steps, also hΓ + hΔ. The respective (black, white) colors are (tie,blue), (tie,red), (red,tie), (blue,tie), (red,red): 4 strict reds, not 6."
  }
}
