{
  "action": "deepen",
  "reason": "Target a height bound across all degrees rather than another denominator extension. The reported quartic and quintic exclusions leave only small radicands to check below c = 10^30, and in degrees s ≥ 7 the numerator is at most 19,306. A negative result would extend the reported radical-unrestricted height exclusion from 10^12 to 10^30.",
  "hypothesis": {
    "idea": "No admissible presentation with c = max(p^s,kq^s) ≤ 10^30 satisfies M² > P³.",
    "why": "A hit requires |p^s/q^s − k|³ < 1/(k p³ q^(s+3)), since P³ < M² ≤ (kq^s)². Thus k is the unique nearest integer to p^s/q^s, and p > q ≥ 2. This gives a finite exact search over numerator-denominator pairs with no defect or radical cutoff.",
    "compute": "Set H = 10^30. For s = 4,5 use the reported cutoffs Q₄ = 2^22 and Q₅ = 2^17: for q > Q_s enumerate certified convergents only for k ≤ floor(H/(Q_s+1)^s), stopping when kq^s > H. For s = 6 enumerate certified convergents for k < 10^6; for larger k scan q ≤ 10^4 and p ≤ 10^5. For 7 ≤ s ≤ 62 scan 2 ≤ q < p ≤ floor(H^(1/s)); no higher degree fits because 3^63 > H. In each pair scan obtain k by exact quotient and remainder. Discard out-of-height or inadmissible cases and compare M² with (|p^s−kq^s|pkq)³ exactly. Return the integers and a convergent certificate for any hit; otherwise report per-degree coverage, distinguishing new checks from inherited exclusions."
  }
}
