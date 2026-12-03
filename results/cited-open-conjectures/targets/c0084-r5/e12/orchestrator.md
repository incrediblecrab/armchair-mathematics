{
  "action": "deepen",
  "reason": "The finite simply-laced cases admit a specific exchange that repairs a lost descent and strictly lowers the reflection-root height. The unresolved step is whether it preserves positive defect. That can be tested locally rather than by scanning larger tops.",
  "hypothesis": {
    "idea": "Let y=s_λx be a positive-defect upward neighbor that loses j∈J, with λ positive. Set γ=−xα_j. Test whether y′=s_(λ−γ)x has positive defect whenever q_w(x)=0.",
    "why": "In finite simply-laced type, yα_j>0 forces yα_j=λ−γ>0. The replacement is upward since x⁻¹(λ−γ)=x⁻¹λ+α_j>0. It restores j because y′α_j=−λ, and y′=s_γ y s_j<y s_j≤w. Its label has strictly smaller height, so positivity-preserving exchanges would terminate at an eligible neighbor even if another descent were lost.",
    "compute": "First test the stronger inequality d_w(y′)≥d_w(y). Group left reflection labels outside the A₂ plane span(λ,γ) by the unique rank-three flat they span with it; the six plane vertices all lie below w. Each flat is A₃ or A₂×A₁. Enumerate its right-j-stable lower ideals containing that hexagon and compare the external-label counts at y and y′. If a local count decreases, retain the exact offending mask and test it in the existing D₈ and E₈ decisive pairs for q_w(y)>0=q_w(y′). A failed exchange is not a counterexample: certify one only if every eligible upward product at x is neutral."
  }
}
