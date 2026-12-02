{
  "action": "deepen",
  "reason": "The fixed-top rank-four search left out nonfixed sources. That distinction mattered in D₈: 30 additional pairs needing a witness had a fixed top and a nonfixed source. The 4,345 known fixed tops give a bounded test without choosing another family of perturbations.",
  "hypothesis": {
    "idea": "In the rank-four system with m_cd=2 and all other off-diagonal exponents 3, a top fixed by c↔d may admit a nonfixed {c,d}-maximal source x with positivity above it but no eligible positive neighbor.",
    "why": "The symmetry pairs a neighbor of x with a neighbor of the swapped source, not necessarily with another neighbor of x. Thus the exhaustive result for fixed sources does not settle these pairs.",
    "compute": "For every fixed maximal top w through length 22, test one source per nonfixed swap orbit. Compute degrees for all maximal vertices in one pass: initialize d_w(x)=ℓ(x) for the downward edges. For each maximal y≤w, delete each letter of one reduced word, retaining even nonreduced products u=ty. Let x be the coset maximum of u. If x<y, increment d_w(x): the same reflection sends x upward into yW_J. Record y as eligible for x only if u=x, equivalently tx=y. Independently mark the downward closure of the positive maxima to detect positivity above each source. For any marked zero-defect source with no eligible positive neighbor, verify directly in the full ideal and report words for x,w, a positive z≥x, and the complete eligible endpoint list with exact degrees."
  }
}
