{
  "action": "deepen",
  "reason": "Defect 7 is the first open case and the last with a cubic gamma polynomial. A negative cubic discriminant on one actual profile would identify a counterexample; a closed suffix search would settle the defect for all sizes.",
  "hypothesis": {
    "idea": "Every nonzero defect-7 row admits two separators 0<a<b with G(−a)≤0≤G(−b), certifiable from a bounded suffix.",
    "why": "The defect-6 proof needs only these two signs, and the gamma degree does not increase at defect 7. A failed common separator identifies a branch to investigate, not a failed row.",
    "compute": "For each parity s, pull back the four gamma coordinates at K=7+s, using mixed differences for unbounded blocks starting at r=14+s. Isolate the sign intervals of the difference cubics to choose branch-specific rational separators; check legal empty prefixes separately. On unresolved branches, test actual prefixes for negative cubic discriminant or a non-real-rooted degree drop, then tighten reachable-prefix bounds. For any hit, independently reconstruct the ordered profile’s P_i and certify that the whole-line Sturm count of its squarefree part is below its degree."
  }
}
