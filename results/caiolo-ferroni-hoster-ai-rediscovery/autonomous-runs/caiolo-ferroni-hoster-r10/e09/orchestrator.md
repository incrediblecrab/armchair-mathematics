{
  "action": "deepen",
  "reason": "The rank-three dual search succeeded by conditioning on the longest line. In rank four, line sizes alone miss a new variable: how many long lines lie in each large plane. That variable can be tested without enumerating the exponentially larger dual lattice for every candidate.",
  "hypothesis": {
    "idea": "Search duals of simple coloopless rank-four matroids with two large planes meeting in zero or one point. At fixed ground-set size and longest-line size, concentrate long lines in one plane or distribute them between the two.",
    "why": "For a simple rank-four matroid, let N(l,p) count incidences of an l-point line with a p-point plane. Exactly l·N(l,p) maximal flat flags have sizes (0,1,l,p,n). This gives a compact exact signature and lets the search distinguish incidence patterns that a line-size histogram merges.",
    "compute": "Start at n=14–30. Generate rank-four erections by planting lines and planes; retain only verified matroids in which every plane is closed under the specified lines and every noncollinear triple belongs to exactly one plane. Cache by N(l,p). Convert maximal-flag counts to permutation rank-sequence counts, reverse and complement the sequences for duality, then invert the flag transform to recover dual flag counts. Evaluate Γ by expanding DH*=V over rank-selected chains. For any apparent failure, publish the labeled lines and planes, recompute H* exactly by the cyclic-complement recurrence, and give the square-free Sturm count. Loss of a common separator is not a counterexample."
  }
}
