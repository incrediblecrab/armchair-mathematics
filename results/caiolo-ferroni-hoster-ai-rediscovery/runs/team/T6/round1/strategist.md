[
  {
    "id": "H1",
    "idea": "Test rank-5 and rank-6 paving matroids with one large hyperplane and a tunable number of circuit-hyperplanes. These are the first ranks where γ-positivity alone does not settle the conjecture.",
    "why": "Write H*(x)=(1+x)^(r−1)Γ(x/(1+x)^2). In these ranks Γ(t)=a+bt+ct² has nonnegative coefficients, so failure is equivalent to Δ=b²−4ac<0: negative t has two negative preimages, and nonreal t has no real preimage. The nonmatroid in Remark 7.4 has (a,b,c)=(4,19,23) and Δ=−7. Large and small hyperplanes give different corrections to precisely these three coefficients.",
    "compute": "For r∈{5,6} and r+1≤n≤24, take B={0,…,s−1} in {0,…,n−1}, with r≤s<n. Group the r-sets R satisfying |R∩B|≤r−2 by element sum modulo n. From the largest group (least residue on ties), take the first k sets lexicographically. These sets and B are blocks meeting pairwise in at most r−2 points, so the r-sets contained in no block are the bases of a paving matroid. Start with uniform flag counts: for each block of size h replace its binomial(h,r−1) ordinary hyperplanes by that one block, retaining all flats of rank ≤r−2. Invert flag counts and apply Theorem 4.9. Γ is affine in k, so Δ is at most quadratic; check every integer k from zero to the group size.",
    "progress_signal": "A negative Δ gives a reproducible block list, the exact H* from (a,b,c), and an integer certificate. Otherwise report the minimum Δ/a² and its parameters over the grid."
  },
  {
    "id": "H2",
    "idea": "Delete nearly an entire pencil of hyperplanes from a finite projective geometry, leaving points in as few as two pencil directions.",
    "why": "For full PG(r−1,q) at fixed r, complete flags have strictly higher q-degree than any shorter flags. Theorem 4.9 therefore gives H*(x)/H*(0) → (1+x)^(r−1): all roots approach −1. Removing most pencil directions tests a perturbation of this multiple-root limit rather than of widely separated roots.",
    "compute": "Use 5≤r≤12, prime q∈{3,5,11,31,127}, and delete all points on X₂=jX₁ for 0≤j<m, testing 1≤m<q. Any subspace not contained in a deleted hyperplane is spanned by surviving points: otherwise it is covered by at most m+1≤q proper subspaces. Thus the number of surviving j-dimensional flats for j≥1 is N_j=[r choose j]_q−m[r−1 choose j]_q+(m−1)[r−2 choose j]_q, using Gaussian binomials. For nonempty ranks s₁<⋯<sₖ the flag count is N_{s₁} times the product of [r−sᵢ choose sᵢ₊₁−sᵢ]_q over i<k. Invert and apply Theorem 4.9; only two transforms per (r,q) are needed because Γ is affine in m.",
    "progress_signal": "For a hit, give (r,q,m), exact H*, and the Sturm variations at −∞ and +∞ for the square-free part of Γ. A variation difference below its square-free degree certifies nonreality. Full counts throughout would rule out the entire stated grid despite the limiting root collision."
  },
  {
    "id": "H3",
    "idea": "Test unequal series extensions of the dual Vámos matroid, placing the long series classes in inequivalent positions.",
    "why": "The rank-4 core cannot itself fail, but series extension raises the rank. Taking another member of a series class increases rank until the last member, when dependence on the remaining Vámos elements matters. Unequal lengths shift these exceptional steps to different flag ranks, unlike a paving perturbation confined to hyperplanes.",
    "compute": "Let V have rank 4 on four pairs A,B,C,D, with all four-sets bases except the pair unions AB,AC,AD,BC,BD. Replace element i by m_i parallel copies, then take the matroid dual M. Give two distinct elements lengths in {2,3,5,8}, all others length 1; test ordered placements up to symmetry. A subset with copy counts s has rank ρ(s)=Σs_i−4+rk_V({i:s_i<m_i}). Keep s as a flat type exactly when every available single increment increases ρ. In a flat of type s, subflats of flat type u≤s have multiplicity ∏ᵢ binomial(s_i,u_i). Use these weights in Propositions 4.6–4.7 to compute H* on at most 9²·2⁶=5184 types per case, then extract Γ.",
    "progress_signal": "Report the multiplicity vector, exact H*, and either a strict Newton inequality violation for γ_j/binomial(deg Γ,j) or a square-free Sturm count proving nonreality. If Newton finds nothing, complete the Sturm checks: an all-real grid is evidence for the conjecture in this nonrepresentable family, not a proof in general."
  }
]
