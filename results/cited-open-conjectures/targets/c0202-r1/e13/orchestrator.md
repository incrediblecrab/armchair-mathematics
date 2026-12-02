{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. One tractable remaining test is the step immediately **before** an odd-weight power. By the pairing result, such a successor cannot follow an exempt step, so a displayed-word failure here would count.",
  "hypothesis": {
    "idea": "Search for a minimum rotation b=U^k, with U primitive of odd weight and k odd and at least 3, whose immediate predecessor is not a one-bit flip of b.",
    "why": "Let d=|U|. Every minimum rotation c of length kd ranked below b must first differ from b within 2d bits. Otherwise rotating c left by 2d moves its first difference earlier without changing its comparison sign: b repeats after 2d and U² has even weight. That rotation would rank below c. Thus only the first 2d flip positions can supply a displayed predecessor, regardless of k.",
    "compute": "Start with 8≤d≤24, k in {3,5,7}, and kd≥40. For each canonical b, find the largest lower rank L among nonconstant one-bit flips in its first 2d positions that are themselves minimum rotations; use L=0 if none exists. Search for a nonconstant minimum with rank strictly between L and rk(b). This is an exact failure test: if the interval is occupied, the true predecessor cannot be a one-bit flip. Recover its rank a by binary search on T, then report both words, rotation minima, predecessor root and period, T(a)−T(rk(b)), and all relative Hamming distances. Distinguish a displayed-word failure from a graph nonedge."
  }
}
