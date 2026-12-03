{
  "action": "deepen",
  "reason": "The two-axis extension at q=8 is still untested. Both extra sites lie in the same plane, so every candidate 8- or 24-sum splits into two parts whose lengths are multiples of eight. This gives an exact search without enumerating all tag assignments.",
  "hypothesis": {
    "idea": "Test whether 47 terms in G=C₈³⊕C₂², projected onto {0,1}³∪{(2,0,0),(0,2,0)} with both extra sites occupied, can avoid a 24-sum. Here D(G)=24 and k=3 is exactly the conjectured onset.",
    "why": "Let R_j(h) be the attainable sums in C₈²⊕C₂² from h terms in the plane with third coordinate j. An L-sum exists exactly when R₀(L−h) intersects −R₁(h) for some h in {0,8,…,L}, for L=8 or 24. Thus an 8-sum lies entirely in one plane and rules out the profile by the reserve lemma; only four splits need testing for a 24-sum.",
    "compute": "Use a finite constraint search over the 40 tagged multiplicities, each at most seven since eight equal terms give an 8-sum. Require total 47 and both extra sites occupied. For each candidate, compute the plane sets by subset DP with witness recovery. For every recovered 8- or 24-sum with multiplicities w, add the cut that some used multiplicity must be below w; this eliminates every profile containing that witness. If a candidate survives, report its multiplicities and independently compute the full indexed coefficient N₂₄. If the constraints exhaust, record an exclusion only for this support."
  }
}
