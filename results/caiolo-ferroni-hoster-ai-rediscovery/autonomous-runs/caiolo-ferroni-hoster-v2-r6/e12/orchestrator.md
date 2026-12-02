{
  "action": "extremes",
  "reason": "Test projective restrictions at point density \(c/q\), where a positive fraction of lines can be empty or singletons while every plane is still spanned. This crosses the boundary of the projective deletion result. In this regime the entire dual Chow polynomial depends on just three integer statistics, so high ranks are accessible without enumerating their lattices.",
  "hypothesis": {
    "idea": "Simultaneous loss of atoms and lines in a restriction of PG(r−1,q) can split a pair of gamma roots off the real axis. Search ranks 7–16 rather than relying on the rank-5 discriminant.",
    "why": "Suppose the retained points span every ambient plane within that plane. Then every flat of rank at least 3 survives. Write n for the retained point count, L for the ambient line count, and e,s for the empty and singleton line counts. A flag using ranks 1 and 2 has n·[r−1]_q−s possible initial point-line incidences; one using rank 2 but not 1 has L−e−s possible initial lines. All continuations above these initial choices have the usual Gaussian counts.",
    "compute": "Build G exactly as an affine function of (n,e,s) from the flag formula. Locate sensitive parameters first near the binomial occupancy profile at density c/q, then vary the line histogram subject to the exact constraints Σh_j=L, Σj h_j=n·[r−1]_q, and Σ binom(j,2)h_j=binom(n,2), with e=h_0 and s=h_1. Treat a failing histogram only as a search target. For a certificate, give an explicit retained point set, verify plane spanning and the three counts, rebuild H* by incidence inversion, and compare its squarefree degree with its exact nonpositive Sturm count."
  }
}
