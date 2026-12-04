{
  "action": "deepen",
  "reason": "The rank-three H₄ restriction result settles the restriction branch of every rank-four induction step. A smallest non-inductively-factored nice partition inside H₄ must therefore have no valid first deletion. This gives a size-unbounded search target stronger than requiring a collision at every plane.",
  "hypothesis": {
    "idea": "Every nice rank-four subarrangement of H₄ has a plane H whose deletion partition is nice and whose outside-block trace map is bijective with nice induced restriction partition.",
    "why": "Such a plane reduces the problem to a smaller deletion. If the deletion drops to rank three, project its normal span along any H₄ normal outside that span: the projection is injective there and realizes the deletion inside a rank-three H₄ restriction. Thus an exhaustive no-obstruction result would establish inductive factorization throughout this family.",
    "compute": "Search the 60 normals up to symmetry, without a size cutoff, for a nice four-block partition in which every selected H fails at least one of the three stated pivot tests. Use exact flat incidences for deletion and restriction niceness; do not infer either from collision freedom. If the search is satisfiable, output the normals and blocks, deduplicate the restricted signs of the 14,400 H₄ chambers, and test every antipodal base pair. Claim a counterexample only with a coefficient mismatch or a pair lacking a join at every base; a pivot obstruction alone is not one."
  }
}
