{
  "action": "team",
  "reason": "The Tits action attains equality. Test the remaining maximal stabilizers in He, Ru and HN in parallel: explicit subgroup generators can settle class intersections even where the character-table search left the fusion unresolved.",
  "hypothesis": {
    "idea": "Use one faithful ATLAS representation of each ambient group to identify which classes meet each untested stabilizer.",
    "why": "A missed class contributes exactly its reciprocal centralizer order. An ambiguous class match can be left unresolved if the mass of classes already proved absent reaches 89/325.",
    "compute": "Skip stabilizers already excluded. Construct each remaining H from verified maximal-subgroup generators and enumerate its class representatives, checking that their class sizes sum to |H|. Compare them with ambient class representatives by cycle type or elementary divisors in the same representation. Count only fingerprint mismatches as proven misses; if their mass is below target, resolve ambiguous matches by conjugacy tests in G. Report a counterexample only with the explicit H, complete missed-class list, exact derangement count D and strict inequality 325D < 89|G|."
  }
}
