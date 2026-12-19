{
  "action": "deepen",
  "reason": "Earlier top extensions sometimes erased every detector but also erased every positive above the source. A vertex of defect at least two cannot lose all its defect when the top rises by one cover. This gives a way to search for detector loss while guaranteeing that a positive survives.",
  "hypothesis": {
    "idea": "In affine B₃ or the (4,6,2) triangle, look for a zero source x whose upward detectors all have defect one, but with some z ≥ x of defect at least two. Test every Bruhat cover w ⋖ v of the top, not just simple ascents.",
    "why": "For y ≤ w, let n(y) count its reflection neighbors in [e,v] minus [e,w]. Exactly q_v(y) = q_w(y) + n(y) − 1. Thus z stays positive, and an old detector disappears precisely when it has defect one and gains no neighbor.",
    "compute": "Enumerate cover pairs by deleting letters from a reduced word for each v and retaining length-one drops. For each seed, require n(x)=1, n(y)=0 at every old detector, and n(y)=1 at every old zero upward neighbor. Then only one check remains: the unique new neighbor of x must have defect zero in [e,v]. For any survivor, independently recompute the full star by subwords and deletions and report reduced x,z,v and all required degrees with J empty."
  }
}
