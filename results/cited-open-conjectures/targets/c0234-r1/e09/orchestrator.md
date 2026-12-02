{
  "action": "team",
  "reason": "A single integer word could settle k=19,20 in every remaining characteristic except 7. Test it alongside two finite searches where exhaustion, unlike failure of a matching family, can certify a counterexample.",
  "hypothesis": {
    "idea": "At k=20 try (h,−h), without reversal, for h=(1,12,5,−7,−12,−5,−3,4,15,−14,6,10). Independently test (20,7) and (42,4) by full-product enumeration.",
    "why": "The word comes from subdividing a four-cycle with effective weights (−60,20,10,30)/7: their sum and their opposite-pair product sum both vanish. Every increment survives reduction in characteristic at least 11. Characteristics 2,3,5 are already covered at k=20, so one F₇ circuit would close the last gap.",
    "compute": "1. Replay the 24 moves over the integers using (1). Verify endpoint closure and report the exact incidence residuals; nonzero increments then certify cyclic backtracklessness after reduction. 2. At (20,7), enumerate the 6·7⁵ choices of d with deg d≤5 and d(0)≠0, set c=d(0)², and peel the ordered factor splits of [c+(cs⁶−d)d]/s. 3. At (42,4), normalize c=1: scaling all upper increments by λ preserves closure and multiplies c by λ²³, a bijective power on F₄*. Enumerate the 4¹¹ choices of deg d≤10 and split 1+s(s¹¹−d)d. Replay any witness. For a negative result, account for every admissible ordered split, including unit multiples, and give reproducible exhaustion counts."
  }
}
