{
  "action": "deepen",
  "reason": "Target the 15,996 unresolved rank-eight indicator records. For a fixed planted triangle, one rational hive outside it suffices; there is no need to enumerate 254 hives at scale 21. Each failed candidate can also exclude infinitely many possible boundaries.",
  "hypothesis": {
    "idea": "One unresolved triangle T = conv(0,U,V) admits an integral anchor hive A with valid partition boundaries, exactly the three planted integral hives, and a rational hive outside A+T.",
    "why": "If y is a rational offset outside T with denominator D, the three planted vertices give binom(D+2,2) distinct integral vertex sums at scale D. The hive D(A+y) is outside their triangle, so the count exceeds both proposed laws.",
    "compute": "Allocate 64 runs to the projected records, smallest first. Write s for the rhombus slacks of A and R for the rhombus matrix on zero-boundary offsets. Solve exactly for an integral A and rational y with valid boundaries, s,s+RU,s+RV,s+Ry all nonnegative, and y outside T; the last test is a finite disjunction of linear inequalities because U,V are fixed. At each feasible anchor, search for an integral w outside {0,U,V} with s+Rw nonnegative. If none exists, retain the boundary, exhaustive base count, y and a separating functional. If w exists, require some s_i < -(Rw)_i in every subsequent solve for that record. This cut excludes every slack vector dominating the rejected one, so Dickson's lemma guarantees termination per record without a partition-size cutoff. Report unfinished records separately from proved infeasibility."
  }
}
