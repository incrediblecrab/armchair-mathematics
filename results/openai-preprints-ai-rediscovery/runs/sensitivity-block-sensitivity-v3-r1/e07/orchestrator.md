{
  "action": "deepen",
  "direction": "notP",
  "reason": "Target degree-four seeds with sensitivity at most 4 and fractional packing weight q>16. After dropping inactive coordinates, the existing bounds leave 29≤n≤32. Derivative rigidity offers a way to search this window without enumerating truth tables or assuming symmetry.",
  "hypothesis": {
    "idea": "Call a coordinate regular if its Boolean derivative has density 1/8. Show that a quartic ANF monomial on four regular coordinates forces n≤8. Thus every quartic monomial of a candidate must meet the exceptional coordinates.",
    "why": "On each four-cube fiber of that monomial, truth-table parity is odd, so each of the four directions has at least one crossing edge. Regularity makes the average exactly one per direction, hence every fiber has boundary four and is a singleton or its complement. Write it as h(z) XOR [y=g(z)]. The cubic ANF coefficients make g affine. At the exceptional vertex y=g(z), all four internal directions cross, so no external direction can cross there. Consequently an external direction preserving g is inactive, while one changing g must toggle h and has derivative density 7/8. Total influence at most 4 then gives 4/8+(n−4)·7/8≤4.",
    "compute": "Certify the four-cube boundary lemma and the fiber reduction in Lean. Use the Reed–Muller weight gap for nonzero cubic derivatives: a nonregular direction has density at least 3/16, so at most 2(32−n) directions are exceptional. This eliminates n=32 outright. For n=31,30,29, condition on at most 2,4,6 exceptional bits respectively: each resulting slice has degree at most three, and each regular derivative must be the indicator of a codimension-three affine flat. Enforce consistency across slices and test q>16 on actual completions; a feasible relaxation is not a seed."
  }
}
