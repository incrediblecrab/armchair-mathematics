{
  "action": "deepen",
  "reason": "The evidence favors Sun’s conjecture. Binary quadratic forms offer a new way to rule out misses at every size, including in the least-tested branch n ≡ 1 mod 3.",
  "hypothesis": {
    "idea": "Search for planes on which every three-square representation of 20n+2 is automatically good. One explicit example rules out a miss whenever m=10n+1 is represented by x²+22y².",
    "why": "The identity 2m=(x+2y)²+(x−2y)²+(6y)² gives the certificate. If 5 divides y, the last coordinate works; otherwise x²+2y² ≡ 1 mod 5 forces y² ≡ 1 and x ≡ ±2y mod 5, so one of the first two works. In particular this covers every prime m ≡ 1 or 7 mod 8 that is a nonzero square mod 11: such a prime splits at discriminant −88, and the only other reduced form, 2x²+11y², takes odd values only at 3 or 5 mod 8.",
    "compute": "Enumerate primitive plane normals a with squared length at most 500 for which a·s is nonzero mod 5 for every sign vector s. On each plane, restrict to integer vectors of even coordinate sum and reduce the integral binary form ||b||²/2. For discriminants with one class per genus, derive exact prime and squarefree-composite representation criteria. Intersect their union with the surviving mod-3 and mod-7 branches; report newly excluded classes with their plane identities, without treating uncovered targets as misses."
  }
}
