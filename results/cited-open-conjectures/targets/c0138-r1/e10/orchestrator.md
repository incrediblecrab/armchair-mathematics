{
  "action": "team",
  "reason": "Three complementary searches can settle every degree at c ≤ 10³¹. The key simplification is a sign-independent defect bound: even in the quartic band extending to q = 2,000,000, large radicands require testing only five defect magnitudes.",
  "hypothesis": {
    "idea": "No admissible presentation with c ≤ 10³¹ satisfies M² > P³. Test quartics, quintics, and degrees 6–10 independently; the existing exclusions cover all other degrees at this height.",
    "why": "A win requires D³ < M²/(p³k³q³). Since p³ ≥ M^(3/s) and M ≤ kqˢ, this gives D³k^(1+3/s) < q^(2s−6). For quartics this is D¹²k⁷ < q⁸; for sextics it is D²k < q⁴. Both bounds hold for either sign of d.",
    "compute": "1. Quartics: scan exact convergents for k ≤ 10⁶ through kq⁴ ≤ 10³¹, skipping certified ranges. For k > 10⁶ the height forces q < 2,000,000, and the defect bound gives D ≤ 5. Above the certified q ≤ 100000 range, lift p⁴ ≡ ±D modulo the fourth power of the largest prime-power divisor of q, keeping every unit branch including those at 2; enforce full q⁴ divisibility and p⁴ ≤ 10³¹. 2. Quintics: only q > 100000 and 5001 ≤ k < 10⁶ remain. Extend exact convergents through kq⁵ ≤ 10³¹. 3. Degrees 6–10: scan convergents for k ≤ 10⁶, then enumerate nearest k for pˢ ≤ 10³¹ and 10⁶qˢ < 10³¹. In the largest pass, s = 6, q ≤ 14677 and D < q²/1000, so reject p unless its sixth power modulo q² lies within q²/1000 of zero before doing full-power arithmetic. In each pass apply the exact M² > P³ test and report completed ranges separately."
  }
}
