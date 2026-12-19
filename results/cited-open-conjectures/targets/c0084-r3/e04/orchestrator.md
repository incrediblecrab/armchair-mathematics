{
  "action": "team",
  "reason": "The F₄ slice search and signed four-plane insertion search both eliminated known detectors, but neither exhausted its endpoint pairs. Close those gaps and test whether the sole surviving detector in affine C̃₃ can disappear when both coordinate blocks have size two.",
  "hypothesis": {
    "idea": "Test three cases in parallel: unrestricted F₄ endpoints; signed four-plane endpoints not obtainable by the tested insertions; and the middle-node parabolic of affine C̃₄ with vertex (½,½,0,0).",
    "why": "All of F₄ has only 1,152 elements, so it admits a definitive test for every J. The 263 signed insertion near misses each had exactly one replacement detector. In affine C̃₄, unlike the tested C̃₃ case, the integral coordinates can also be exchanged; this gives a concrete new maximality constraint to test.",
    "compute": "In F₄, test every comparable pair using J = D_R(x) ∩ D_R(w) and all 24 reflections. In B_n/P₄, exhaust all 16·binom(n,4) maximal representatives for each n from 5 through 10, counting all n² reflections. In C̃₄, exhaust middle-node maximal tops through length 22, obtaining all Bruhat edges from inversion reflections of upper vertices in each ideal. In each search, mark witness existence by downward propagation, independently of adjacency. For any failure, return x,w,J, a positive witness, and the complete literal maximal upward neighbor list with exact degrees; do not substitute maximal lifts for neighbors."
  }
}
