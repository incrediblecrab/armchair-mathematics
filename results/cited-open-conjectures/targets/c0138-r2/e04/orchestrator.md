{
  "action": "deepen",
  "reason": "The quartic searches concentrated on unit defects. An exact cutoff makes it practical to test every radicand, both defect signs, and every denominator through 2^22, without assuming the denominator is a prime power.",
  "hypothesis": {
    "idea": "Look for a quartic counterexample with 2 ≤ q ≤ 2^22, splitting at k = 2^20.",
    "why": "A hit requires D³p³k³q³ < M² ≤ (p⁴)^(3/4)(kq⁴)^(5/4) = p³k^(5/4)q⁵. Thus D¹²k⁷ < q⁸. For q ≤ 2^22 and k ≥ 2^20 this gives D¹² < 2^36, so only D = 1,…,7 need testing.",
    "compute": "For 2 ≤ k < 2^20, skip perfect fourth powers and enumerate certified continued fractions of k^(1/4) until the denominator exceeds 2^22. For larger k, solve p⁴ ≡ ±D mod q⁴ for D = 1,…,7 by prime-power lifting and CRT, including even q. Keep only D³p⁷ < 2q⁹: every hit has kq⁴ > p⁴/2 and D³p³k < q⁵. Recover k exactly, check eligibility, and compare M² with (Dpkq)³ in integers. Report either a witness with its exact certificate or the completed denominator range."
  }
}
