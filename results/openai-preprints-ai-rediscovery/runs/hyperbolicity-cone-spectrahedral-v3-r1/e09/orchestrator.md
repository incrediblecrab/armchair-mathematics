{
  "action": "deepen",
  "direction": "notP",
  "reason": "A singular quadratic map can refute P only if the obstruction applies to arbitrary pencils. Target a necessary normal form that removes arbitrary positive maps from the threshold test without assuming that every such map is completely positive.",
  "hypothesis": {
    "idea": "Suppose T is unital and positive and Y ⪰ Q(x) iff T(Y) ⪰ V(x)ᵀV(x). Compress to the span W of the fibres ker T(I−yyᵀ) over unit y. On W, prove that T is an isometric compression of Y ↦ Y⊗I and that the threshold equivalence survives.",
    "why": "At Y₀=Q(x)+I−yyᵀ the threshold matrix is PSD and singular, since subtracting any εI violates feasibility. A kernel vector therefore lies in both ker T(I−yyᵀ) and ker(T(Q(x))−V(x)ᵀV(x)). It detects every Y with yᵀ(Y−Q(x))y<0. Only one witness per (x,y) is needed; equality on the entire fibre is not justified.",
    "compute": "Choose a basis wᵢ of W from fibres labelled by yᵢ. Prove first in Lean that wᵢᵀT(aaᵀ)wⱼ=cᵢⱼ(aᵀyᵢ)(aᵀyⱼ): PSD Cauchy–Schwarz gives vanishing on both hyperplanes, and polarization handles coincident fibres. Evaluate at one a avoiding all basis hyperplanes to get [cᵢⱼ] PSD by diagonal congruence. Factor it as a Gram matrix of uᵢ. Then wᵢ ↦ yᵢ⊗uᵢ intertwines the compressed quadratic forms on rank-one matrices, hence on all symmetric matrices; T(I)=I makes it isometric. This yields a size-independent necessary condition, not yet a counterexample."
  }
}
