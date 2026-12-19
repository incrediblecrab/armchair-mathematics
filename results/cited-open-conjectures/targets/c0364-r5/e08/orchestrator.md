{
  "action": "deepen",
  "reason": "The reported s=8 minimum of nine makes s=9 the next unresolved rank-eight test. The key threshold is only four: proving that lower bound on every degree-one generator excludes an entire gap pattern at all partition sizes.",
  "hypothesis": {
    "idea": "Every strict rank-eight s=9 boundary with 12–17 positive gaps has at least four unit hives.",
    "why": "Every such boundary decomposes as a degree-one generator plus an integral boundary in the closed Horn cone. Saturation supplies a hive for the residual, so four hives at the generator give four distinct hives at the original boundary.",
    "compute": "Enumerate degree-one generators by gap-pattern symmetry orbit in the exact trace lattice, retaining replayable basis-completeness certificates. For each generator g, first test whether g−h lies in the closed Horn cone for a previously certified four-hive boundary h; otherwise enumerate LR tableaux, stopping at four. For any generator with exactly three tableaux, retain the partitions and exhaustive unit count, then compute the exact fiber dimension d. If d≥3, test M=2 through 2d−2 for a single count outside both formulas: each degree-d difference already vanishes at 0 and 1, so together they have at most 2d−4 further roots. If d=2, test M=2 directly. A low-count generator alone does not clear its translates."
  }
}
