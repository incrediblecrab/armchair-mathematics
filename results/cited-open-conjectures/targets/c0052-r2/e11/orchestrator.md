{
  "action": "deepen",
  "reason": "Defect 6 is the first unresolved case. Its cubic gamma polynomial needs two separators, but each separator can be found by a univariate sign test rather than a search over pairs.",
  "hypothesis": {
    "idea": "For each parity, a bounded suffix determines 0<a<b such that every reachable defect-6 row satisfies G(-a)≤0≤G(-b).",
    "why": "Together with g₀,g₃≥0, these signs force every nonzero cubic row to be real-rooted. Weak inequalities and degree drops are covered by taking a limit of cubics with strict alternating signs.",
    "compute": "Pull back all four gamma coefficients with K=6+s. For each suffix, form the Newton-difference cubics D(w)=A−Bw+Cw²−Ew³. Isolate their positive roots exactly and intersect their sign intervals to find a<b with every D(a)≤0 and every D(b)≥0. Prepend blocks only on unresolved branches; check empty prefixes directly. If a branch resists closure, test actual profiles there, not artificial coefficient mixtures. For any negative cubic discriminant, report the ordered multiplicities, i, exact P_i, and a whole-line Sturm count for its squarefree part."
  }
}
