{
  "action": "deepen",
  "reason": "The clique-three audit suggests a concrete next test for clique number four: keep degree centering, but replace each reciprocal degree by its value on the balanced extremizer. The resulting PSD witness is still exact at equality, and its error depends on at most six vertex draws. That makes an exact flag certificate possible without handling variable denominators.",
  "hypothesis": {
    "idea": "Let e=1/√n be the normalized all-ones vector, P=I−eeᵀ, and M=(J−A)/n. Test whether ‖A/n+4PM²P‖²_F≤9/16 for every K₅-free graph with δ≥9/16.",
    "why": "The correction 4PM²P is PSD. On a balanced complete four-partite graph, M²=M/4 and the correction exactly cancels the negative part of A/n. Below the proposed density cutoff, s⁺/n²≤δ already suffices.",
    "compute": "Write b_j=eᵀMʲe and t_j=tr(Mʲ). The squared norm is exactly δ−8(t₃−2b₃+b₁b₂)+16(t₄−2b₄+b₂²). First try to falsify this bound on unbalanced four-partite graphs and independently weighted KG(9,2) bags. If it fails, compute the actual D by exact quotient root isolation before interpreting the result. If it survives, expand the displayed polynomial on six-vertex K₅-free masks and seek a rational flag decomposition using δ−9/16≥0; retain the coefficients and verifier."
  }
}
