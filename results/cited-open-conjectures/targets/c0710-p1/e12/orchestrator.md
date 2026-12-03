{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but 14 hits in 70 terms would beat the benchmark’s 13. Splitting those 70 terms into two halves forces seven hits in one half. This gives one search covering every candidate span through 69, not just span 58.",
  "hypothesis": {
    "idea": "A seven-hit pattern in 35 terms can constrain the common slope enough to recover a winning progression or rule out every 70-term extension.",
    "why": "Normalize the seven indices to start at zero. There are only C(34,6) patterns before reflection. A complete slope list for any contained quintet constrains the whole pattern; even without a complete list, modular restrictions inferred from the seven hits constrain where the other seven can lie.",
    "compute": "Enumerate the normalized patterns. For each recovered primitive slope, test every 70-term window containing the pattern, including windows starting before index zero. For unresolved patterns, use primes certified not to divide q by a sextet infinity-disk witness: enumerate compatible translates of both quadratic-residue signs and intersect their allowed index sets across primes. Prune only if no compatible intersection leaves 14 positions in one window. For any win, return (N,q,a)=(70,q,a) and 14 distinct indices with exact integer square roots. An unresolved pattern is not a win."
  }
}
