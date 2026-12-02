{
  "action": "synth",
  "reason": "The rank-four sweep found common Eulerian separators, but only for coordinate-pair supports. The rank-three near-miss showed why realizability matters: a fractional profile failed until the largest flat’s intersection constraints were imposed. Combine those findings to search beyond the tested representations.",
  "hypothesis": {
    "idea": "For every simple rank-four N on n elements, the Eulerian A_{n−5} gamma roots separate the gamma roots of H*(N*). Test this stronger claim first for 10≤n≤30.",
    "why": "Let t_{kh} count incidences of a k-point line in an h-point plane. Exactly k·t_{kh} maximal flags have layer sizes (1,k−1,h−k,n−h). For each such flag, counting permutations whose four layer minima occur in order gives its rank-word contribution. Reverse and complement the word for duality. Thus every signed separator evaluation is linear in t, without assuming N is representable.",
    "compute": "Minimize each signed evaluation over nonnegative incidence profiles. With L_k lines and P_h planes, impose Σ_k binom(k,2)L_k=binom(n,2), Σ_k binom(k,2)t_{kh}=binom(h,2)P_h, and Σ_h(h−k)t_{kh}=(n−k)L_k. Use rational cuts in the observed separator gaps for exact LP certificates. At a violating vertex, mark a largest plane and enforce that every other plane intersects it in at most a line and every external line in at most one point. Pursue surviving integer profiles by constructing explicit flats and checking the matroid axioms. A missed cut is not a counterexample: recompute H* by QH*=R on the realized lattice and require an exact Sturm deficit for the square-free gamma polynomial."
  }
}
