{
  "action": "deepen",
  "reason": "At (n,p,q)=(36,2,6), the pairwise exchange tests leave one mechanism open: insertions from three or more tied products may share enough deletions to give a net gain. The proposed two-swap experiment can test six optimal products using the same six coordinate blocks.",
  "hypothesis": {
    "idea": "Partition [36] into a 4-point core, four labeled pairs, and a 24-point core. Each of the six choices of two pairs gives an 8-point left block together with the 4-point core. Search the union of the six products for a compatible family larger than 4,305,482,709.",
    "why": "Each product requires at least 5 left points and at most 11 right points. Any two products differ by a previously tested swap, but those pairwise bounds do not control the combined deletion cost of insertions from several products.",
    "compute": "Fix one product A. Enumerate count vectors x in the six-product union with capacities c=(4,2,2,2,2,24) and weights w(x)=∏ᵢ binom(cᵢ,xᵢ). Two full orbits conflict exactly when Σᵢ max(0,xᵢ+yᵢ−cᵢ)<2 or Σᵢ max(0,cᵢ−xᵢ−yᵢ)<6; these are the minimum common ones and common zeros. Seek conflict-free insertions T outside A with w(T)−w(N_A(T))≥1, charging each conflicting A-orbit only once. For a gain, output T and the exact two weights: (A minus N_A(T)) union T is the explicit witness. Scope any exclusion to full-orbit families in this union."
  }
}
