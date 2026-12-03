{
  "action": "deepen",
  "reason": "The polynomial-seed screen can fail even when an invariant subspace exists. Backward minimal vectors give a different construction in the injective, dense-range, quasinilpotent case: both candidate witnesses have nonzero weak limits. The remaining issue is whether their orbit pairings survive those limits.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Fix a unit u and 0 < ε < 1. Let y_n minimize ‖y‖ subject to ‖Tⁿy−u‖ ≤ ε, set e_n = u−Tⁿy_n, and set x_n = Tⁿ⁻¹y_{n−1} for n ≥ 1. Seek a subsequence n_i such that for every k ≥ 1, sup_{j>i} |⟨Tᵏx_{n_i},e_{n_j}⟩| tends to zero as i tends to infinity.",
    "why": "The minimizing condition gives Re⟨u,e_n⟩ ≥ ε², while ‖x_n−u‖ ≤ ε. Thus common weak subsequential limits e and x are both nonzero. The triangular estimate allows taking j to infinity first and i second, giving ⟨Tᵏx,e⟩ = 0 for every k ≥ 1. Then Tx is nonzero by injectivity and its closed orbit span lies in e⊥. A diagonal estimate alone does not justify this conclusion.",
    "compute": "First formalize the diagonal bound |⟨Tᵏx_n,e_n⟩| ≤ ε(1+ε)‖Tᵏ⁻¹‖‖y_{n−1}‖/‖y_n‖; quasinilpotence makes the ratio tend to zero along a subsequence. For the off-diagonal step, use B_n = Tⁿ(T*)ⁿ and e_n = λ_n(B_n+λ_n I)⁻¹u, with λ_n chosen so ‖e_n‖ = ε. Test the triangular estimate on quasinilpotent bilateral weighted shifts before trying to derive it from B_{n+1} = T B_n T* in general."
  }
}
