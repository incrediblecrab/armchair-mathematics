{
  "action": "deepen",
  "reason": "Use the classification of progressions attaining Q(52), not just the bound Q(52)=12. If its equality cases cannot extend to 13 hits, N=53 follows independently of the reported sieve, and N=54 reduces from three anchor choices to one.",
  "hypothesis": {
    "idea": "Every 13-hit progression of length 54 must hit {0,1,52,53}.",
    "why": "The first and last 52-term windows each omit only two terms. If neither window can contain 12 hits in a winner, both omitted pairs must consist entirely of squares. For the translated, square-scaled benchmark, 13 consecutive positive roots coprime to 6 run from r to r+36, spanning at least ((1+36)^2−1)/24=57 index steps. They cannot fit even in 57 terms.",
    "compute": "Check the precise N=52 equality classification in González-Jiménez–Xarles, including its equivalence convention; rescore every exceptional class rather than assuming uniqueness. If the four anchors are forced, test {0,1,52,53} by exact elliptic descent. If rank is positive, enumerate nine further hits in 2,…,51 using the shorter-window bounds and certified exclusions. Retain the certificates; a surviving mask counts only after reconstructing explicit a,q and verifying 13 square indices."
  }
}
