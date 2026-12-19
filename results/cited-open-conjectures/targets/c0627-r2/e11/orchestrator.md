{
  "action": "deepen",
  "reason": "At q=9, k=r=5, the thirteen-point case with maximum multiplicity seven admits a ten-point test independent of the other three columns and of all lifts. It can reuse the existing ternary kernel classes before enumerating thirteen-point supports.",
  "hypothesis": {
    "idea": "Choose ten points of multiplicity at least six and reserve two packets of three equal copies at each. Let P be the resulting 20 packet labels in F₃⁵. Test whether the sums of exactly ten labels cover F₃⁵. If so, the original sequence has a 45-term zero sum.",
    "why": "The deficits from seven total six, so at least ten points have multiplicity at least six and Σ⌊mᵢ/3⌋≥23. After reserving the 20 packets, the remaining 25 terms still contain three disjoint equal triples. Set those triples aside. Among the other 16 terms, tagging 13 in C₃⁶ forces a projected zero sum of length 3, 6, 9 or 12. If its length is 3, remove it and repeat on the remaining 13. This gives length 6, 9, 12 or 15, which the three triples pad to 15. Its lifted sum lies in 3C₉⁵. Under 3C₉⁵ ≅ F₃⁵, each reserved packet contributes exactly its label, so ten packets cancel that sum and supply the missing 30 terms.",
    "compute": "For each existing ten-column ternary class, double each column and compute its exact ten-label sumset by cardinality-indexed subset DP. A sumset of size 243 closes every extension with those ten heavy points. For misses, test alternative allocations of 20 packets from the full support by the same criterion; at least three triples still remain. Retain incomplete sumsets as screen misses only, not counterexamples."
  }
}
