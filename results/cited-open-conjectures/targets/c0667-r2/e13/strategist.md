[
  {
    "idea": "Look for an edge-centered tree whose second eigenvalue is exactly √m, although neither component at the cut has that spectral radius.",
    "why": "Two unequal components can pin an eigenvalue through reciprocal root responses. This requires neither equal branch radii nor a shared semi-infinite-handle energy. Fixing λ₂ also leaves only λ₁ to isolate.",
    "compute": "For 27≤n≤32, generate rooted halves (H,a) of orders 13–16. For m=5,…,12 and s=√m, retain halves with ρ(H−a)<s<ρ(H)<s+U, where U is a certified same-order comet upper gap. Hash the exact rational f_H=χ_H(s)/(sχ_{H−a}(s)). Join complementary orders only when m f_H f_K=1. At s the two-port Schur matrix then has determinant zero and negative trace; the eliminated block is positive definite, proving λ₂=s exactly.",
    "progress_signal": "Report the number of reciprocal matches surviving the radius cutoff, not just near-matches. For any proposed win in this or either search below, give the tree parameters and a strict dyadic upper gap below certified lower gaps for every C(k,n−2k), including k=0."
  },
  {
    "idea": "Test whether two nearby, inequivalent star hubs can act collectively as the rival of a third, distant hub on a different arm of a tripod.",
    "why": "The relevant energy is that of the coupled pair, not either short arm alone. Unequal leaf counts rule out short-arm exchange symmetry, so this tests a mechanism that neither isolated-cap resonance nor a symmetry-sector search measures.",
    "compute": "From one junction grow paths of a,b,L edges, then attach p,q,k leaves at their respective tips. Take 1≤a,b≤4, 6≤L≤24, 2≤p<q≤9 and 4≤k≤9; retain 27≤1+a+b+L+p+q+k≤50. Eliminate leaves and use the path determinant recurrence on all three arms. Count the two largest roots of the full characteristic polynomial by exact inertia or Sturm isolation, retaining arm-pole eigenvalues rather than discarding denominators.",
    "progress_signal": "Rank by the certified finite-tree gap divided by the best same-order comet gap. A ratio interval wholly below one is decisive; a family-wide lower bound above one rules out collective tuning in this grid."
  },
  {
    "idea": "Search for a subcubic counterexample with several irregular branching regions separated by three bare path segments, rather than two caps separated by one handle.",
    "why": "The reported subcubic exclusion starts at 102. At smaller orders, adjacent degree-three vertices can concentrate Perron mass without a high-degree hub. The question is whether that concentration pays for shortening the bare segments; the existing evidence favors the comets.",
    "compute": "Generate all unlabelled trees with nine degree-three vertices, eleven leaves and no degree-two vertices. Discard cores whose nine internal vertices lie on one path. Choose three pairwise vertex-disjoint internal edges lying on a common path. For n=31,33,35 distribute n−20 subdivision vertices over those edges, at least two per edge, leaving every other edge unchanged. For a fast exact rejection, find a dyadic t for which both tI−A and (t+U)I−A have exactly one negative eigenvalue, with U a certified upper gap for one same-order comet. This proves g>U.",
    "progress_signal": "Report the number of distinct subdivision trees and the number not rejected by the inertia test. Isolate both leading roots for every survivor; a failed screen alone is not evidence against the conjecture."
  }
]
