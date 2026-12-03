{
  "action": "deepen",
  "reason": "The previous exhaustive scan was bounded by group order. A scan by primitive degree tests different maximal stabilizers and can count derangements directly, without tables of marks or subgroup class fusions.",
  "hypothesis": {
    "idea": "Test unexamined simple groups in the primitive-group catalogue of degree below 4096, starting with the degree-960 action of Ω₈⁺(2) on cosets of A₉.",
    "why": "Ω₈⁺(2) exceeds the previous order cutoff, and A₉ contains elements of every prime order dividing the parent group. Missing primes alone therefore cannot rule out this action.",
    "compute": "For each untested action, retain its catalogue ID and verify simplicity. In that permutation model, compute conjugacy class representatives x and their centralizer orders c. Check that Σ |G|/c = |G| over all classes, then sum |G|/c only where x moves all points to obtain D. Report a counterexample only if 325D < 89|G|, with the action ID, fixed-point-free class IDs and centralizer orders as the certificate. Use the degree-2925 Tits action as an equality control."
  }
}
