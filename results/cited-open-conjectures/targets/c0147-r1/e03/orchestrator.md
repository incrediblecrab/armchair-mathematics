{
  "action": "extremes",
  "reason": "The six zeros at k=2 have a support explanation. Since λ₁=μ₁, extracting the highest power of one variable in the Macdonald and Schur branching rules removes the common first row without changing [s_λ]P_μ. The reduced target (b−2,1⁷) has eight rows, but the support bound for (b,2,2,1) is seven at k=2 and eight at k=3. Thus k=3 is the first admissible case, not just another sample.",
  "hypothesis": {
    "idea": "Search the first two layers inside the Schur-support boundary, where previously forbidden coefficients become possible.",
    "why": "Macdonald duality gives ωJ_μ[X;q,q^k]=J_{μ′}[(1+q+⋯+q^{k−1})X;q^k,q]. By monomial triangularity, the total exponent on any j variables after substitution is at most L_j=∑ᵢ min(μᵢ,kj): those variables occupy only kj alphabet slots. Schur triangularity therefore forces ∑_{i≤j}λ′ᵢ≤L_j. This provides an exact filter before any polynomial computation.",
    "compute": "First test μ=(b,2,2,1), λ=(b−2,1⁷) for b=4,5 at k=3, using [s_λ]J_μ=(−1)^7[z^7]J_μ[1−z]/(1−z) in plethystic notation. Then scan k=2,3 and shapes of width 4–7 in increasing size, prioritizing targets with L₁−λ′₁ equal to 1 or 2 and enforcing every prefix bound. Extract [s_{λ′}] on the dual side by Vandermonde coefficient extraction in λ₁ variables. Recompute any negative normalized coefficient directly from (1.1) and (2.1), recording μ, λ, k, d and its exact value."
  }
}
