{
  "action": "deepen",
  "reason": "Target C₄³⊕C₂², where D=12 and a 23-term sequence missing 12 would refute the conjecture at k=3. The nine surviving parity profiles admit a new filter that tests binary tags before searching any high digits.",
  "hypothesis": {
    "idea": "A hypothetical 24-term completion forces a decomposable two-form into the kernel of an explicit linear map. Compute that kernel for each affine labelling of the nine profiles.",
    "why": "Let aᵢ∈F₂³ be the low digits and V={x∈F₂²⁴: Σxᵢ=0, Σxᵢaᵢ=0}. Write eᵣ for the elementary symmetric Boolean polynomial and qⱼ=e₂((aᵢⱼxᵢ)ᵢ) for the carry in coordinate j. On the common kernel of the two binary tags, a miss forces P=(e₄+e₆)∏ⱼ(1+qⱼ+hⱼ)=0, where hⱼ are the linear high digits: e₄+e₆ detects precisely the forbidden weights 4, 12 and 20 on V. The degree-12 exterior symbol ω of P on V is independent of every hⱼ. Hence ω∧u∧v=0 for the tag forms u,v. Dependent tags can be padded to an independent pair vanishing on the all-ones vector without introducing a hit.",
    "compute": "Row-reduce t↦ω∧t on Λ²Ann_V*(1), which has only 171 columns. Keep nonzero kernel elements of alternating rank two, exactly the decomposable tag planes u∧v. For each survivor restrict P to ker(u,v): its degree-11 coefficients give linear equations in the high digits. Impose hⱼ(1)=qⱼ(1) for zero total, then test the remaining Boolean identity exactly. For any miss, delete one term and certify the resulting 23-term sequence by indexed DP with F(12,0)=0."
  }
}
