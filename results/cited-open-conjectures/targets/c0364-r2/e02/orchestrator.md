{
  "action": "deepen",
  "reason": "Search backward from fractional hive vertices rather than forward from triples with coefficient three. A half-integral vertex gives a specific doubled hive that cannot be a sum of two original hives.",
  "hypothesis": {
    "idea": "A rank-five or rank-six hive polytope outside the tested gap family has three noncollinear integer hives and a nonintegral half-integral vertex.",
    "why": "The three noncollinear hives give six distinct unordered pair sums at scale two. If v is a nonintegral vertex, 2v is a seventh: an equality 2v=A+B would express v as a midpoint, forcing A=B=v by extremality.",
    "compute": "Collect full-rank sets of tight rhombi from fractional vertices in ranks five and six. For each pattern, solve for small integral partition boundaries b and an integral hive H at boundary 2b satisfying those equalities, with at least one odd interior coordinate. Prioritize smallest total partition size, then enumerate the hives at b exactly. For each count of three, enumerate at 2b even if the original hives are collinear: in that case the seventh hive is not automatic. Report any failure with its partitions, the three base hives, and the exact doubled count."
  }
}
