{
  "action": "extremes",
  "reason": "At the first unresolved length, n=29, any counterexample must have a complement D that is a union of at most five cyclic runs after an affine relabeling. This gives a targeted search without assuming any symmetry of the family.",
  "hypothesis": {
    "idea": "Search shapes D with large overlaps with their own translates. Use those overlaps to rule out an excess before running an exact clique search.",
    "why": "Let d=|D| and let r be the smallest selected mask size. If r=1, every hole lies in one translate. Otherwise every selected mask meets an anchor mask of size r, so the family has at most r N_r holes, where N_r counts H⊆D with |M(H)|≥r. Counting the other translates containing each such H gives (r−1)N_r≤Σ_{s≠0}2^{|D∩(D+s)|}. Thus an excess requires Σ_{s≠0}2^{−|D∖(D+s)|}>1/2. At n=29, if every loss is at least six, the sum is at most 28/64. A shift with loss at most five can be scaled to 1, where its loss counts the cyclic runs of D.",
    "compute": "Enumerate affine representatives of unions of at most five runs in Z_29, starting with d=13 through 16. Apply the overlap filter, then compute N_r exactly and discard D if r N_r≤2^d for every r≥2. On survivors run the exact multiplicity-weighted mask clique test. For any excess, retain D and the selected masks and independently verify pairwise intersection and the strict total multiplicity."
  }
}
