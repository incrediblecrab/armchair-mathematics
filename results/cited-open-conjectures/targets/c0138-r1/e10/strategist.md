[
  {
    "idea": "A quintic witness could have moderate k but a denominator several orders of magnitude beyond 100000. Test the entire band 2 ≤ k ≤ 10^6, 100000 < q ≤ 10^10 by reconstructing at most one fraction per radicand.",
    "why": "A win requires |p/q − k^(1/5)| < 1/(k q² p^(5/3)). This is less than 2^−70 for k ≥ 5001; for smaller k it is also less than 2^−70 throughout the remaining open range q > 10^7. Distinct reduced fractions with denominators at most 10^10 are separated by at least 10^−20.",
    "compute": "Skip perfect fifth powers. Set B = 2^70 and u = floor((k B^5)^(1/5)) by integer root. Use the Euclidean algorithm on the endpoints of [(u−1)/B, (u+2)/B] to find its fraction of least denominator. The interval has width 3/B < 10^−20, so there is no second candidate with q ≤ 10^10. For an in-band candidate check gcd(p,kq) = 1 and compute the signed integer M² − (|p^5−kq^5|pkq)³, with M = min(p^5,kq^5).",
    "progress_signal": "A positive integer difference certifies a witness, with convergence following from the stated Legendre bound. A null result, combined with the logged exclusions, proves that every quintic witness has c > 10^31."
  },
  {
    "idea": "A degree-7 or degree-9 witness could have a small denominator and a radicand too large for a radicand scan. Search the first two base-q digits of the numerator, allowing every signed defect with |d| < 2q.",
    "why": "This covers a high-radicand region without assuming a defect shape: whenever 8p³k ≥ q^(2s−6), the necessary inequality D³p³k < q^(2s−3) forces D < 2q. Also p < q² in both degrees, so writing p = r + uq leaves just one unknown base-q digit after r is chosen.",
    "compute": "For s = 7,9 and 2 ≤ q ≤ 4096, enumerate unit residues 1 ≤ r < q. There are at most four integers d in (−2q,2q) congruent to r^s modulo q. For each, solve s r^(s−1) u ≡ (d−r^s)/q modulo q, retaining every solution 1 ≤ u < q even when gcd(s,q) > 1. Test q^s | p^s−d, recover k by exact division, and check eligibility and M² > (|d|pkq)³.",
    "progress_signal": "Report the number of full q^s divisibilities and the largest exact R among eligible survivors. A null result excludes the entire stated high-radicand region through q = 4096, including composite denominators and both defect signs."
  },
  {
    "idea": "A composite-degree witness could appear as a convergent of a lower-degree root whose numerator and denominator are simultaneous perfect powers. One auxiliary continued fraction can test many original degrees with no restriction on the defect.",
    "why": "Write s = tm. A win gives D < p^(2s/3−1)/(kq), while |p^m/q^m − k^(1/t)| ≤ D/(q^m p^(s−m)). Thus 2q^(2m) times this error is less than 2q^(m−1)/(k p^(s/3−m+1)), which is at most 1 if s ≥ 6m−6. Legendre then forces p^m/q^m to be a convergent of k^(1/t). In particular, t = 6 works for every m ≥ 2.",
    "compute": "For 5001 ≤ k ≤ 15000 and t = 3,4,6, enumerate the convergents X/Y of k^(1/t) through 2 ≤ Y ≤ 10^80 using certified root intervals. Integer auxiliary roots cannot qualify. Test m = 2 for t = 3; m = 2,3 for t = 4; and, for t = 6, every m ≥ 2 for which Y is an exact mth power. Require X to be an exact mth power too, recover p,q by integer roots, and apply the original gcd and M² > P³ tests at s = tm.",
    "progress_signal": "A simultaneous-power convergent gives an explicit candidate rather than just a small norm. A null result excludes all defects in the specified radicand band for sextics through q = 10^40, for octics to the same limit, and for every degree 6m with m ≥ 2 and q^m ≤ 10^80."
  }
]
