{
  "action": "deepen",
  "reason": "Search by hive slack dominance rather than by boundary size or fractional vertex. At fixed rank this gives a terminating exact search: a failed dimension test excludes a whole family of supports, and four unit hives exclude a whole orthant of slack vectors.",
  "hypothesis": {
    "idea": "A counterexample has an integral anchor hive whose fixed-boundary tangent cone either has dimension at least three or is a two-dimensional linear space. Search for such an anchor with exactly three unit hives, starting in rank five, then rank six.",
    "why": "The tangent cone has the fiber's dimension and is a linear space exactly at a relative-interior anchor. For base three, polynomiality settles dimensions zero and one; in dimension two, reciprocity gives F(2)=6+I, so failure requires a relative-interior unit hive. Dimension at least three rules out both laws by degree.",
    "compute": "Use integer linear constraints to generate an admissible integral anchor h with rhombus slacks r=Dh≥0. Put Z={i:r_i=0}. Compute C={v:v has zero boundary, D_i v≥0 for i in Z} exactly. If C fails both tests, require the next anchor to have positive slack somewhere in Z: otherwise its cone is contained in C and also fails. If C passes, enumerate at most three distinct nonzero integral moves v with r+Dv≥0. Finding three gives four unit hives: set q_i=max(0,max_v(-D_i v)) and exclude every r'≥q coordinatewise, since the same moves work there. Support cuts are finite, and Dickson's lemma precludes infinitely many orthant cuts. On a base-three hit, retain the boundary and exhaustive unit list, then count dilations until one value differs from both predictions. Report rank exhaustion only on exact infeasibility."
  }
}
