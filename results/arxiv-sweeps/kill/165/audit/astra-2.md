{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Remark Appendix B.22: “valid for any affine group G = V ⋊ H ≤ AGL(d, 2) with V ≅ F₂ᵈ and ∆ = {0, u, v}, W = span(∆).” Part (a): “Let K = G_∆ and X = Fix_V(K) \\ W. For w ∈ X we have K ≤ C_w := G_{∆∪{w}}, t(w) = 1 and r(w) = [C_w : K]; hence r(w) = 1 if and only if C_w = K.” Part (b): “With N = K_{(W)} and K/N ≤ GL(W) ≅ S₃ one distinguishes” … “(II) 1 < N < K (with K/N ≅ C₂ or C₃);” … “the expected conclusion is that, absent a fixed-point veto, a K-orbit on V \\ W of length at least 4 arises.”",
  "reason": "Remark Appendix B.22 says “any affine group”, so the invariant line ⟨a⟩ does not disqualify this witness; the extracted bound d ≥ 3 is automatic since an independent pair in dimension two spans V and would force N = 1. Here a = e₀ and b = e₁ are independent in F₂⁷, and the six matrices generate exactly the 64 shears A_f(x) = x + f(x)a for linear forms f with f(a) = 0. Since D = W \\ {a+b}, stabilizing D requires fixing its affine span W setwise and its missing point a+b; for each A_f the unique translation that does both is c = f(b)a. Thus |K| = 64, and fixing W pointwise is equivalent to f(b) = 0, giving |N| = 32 and K/N ≅ C₂. For every w outside W there is an f vanishing on W with f(w) = 1, so the K-orbit of w is exactly {w, w+a}, ruling out both alternatives. No supplied passage records or excludes this witness; Remark Appendix B.22(d) reports “the computational verification of dimension 6” and says the steps “are not needed for the main theorem”.",
  "check_next": "To reproduce the count, use the affine lifts in the setwise stabilizer: the first listed generator needs translation by a to swap 0 and a while fixing b; the other five need none. The 124 off-plane vectors should split into 62 two-point orbits."
}
