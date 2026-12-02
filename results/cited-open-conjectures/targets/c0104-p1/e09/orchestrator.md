{
  "action": "deepen",
  "reason": "The evidence favors positivity. The first unresolved boundary is [b³] at a=1; proving it coefficientwise for every rank would force any counterexample to contain a⁴b⁴. A spectral-shift formula isolates the new three-shift interactions without expanding full minors.",
  "hypothesis": {
    "idea": "For every rank and column list J, [b³]M(I₀,J)(x;1,b) has nonnegative x-coefficients. Test whether grouping terms by their final shifted column indices cancels the negative Vandermondes caused by overtaking.",
    "why": "Put c=1−b. The inverse-series identity gives ∂ₜ=eᵘ(1−b)/(1−be^(cu)) ∂ᵤ. Define F(0,m)=δₘ₀ and F(j+1,m)=Σ_{h=0}^m (x+j+ch)F(j,h). Expanding the geometric factor at each derivative gives the exact Wronskian formula M=(1−b)^(ΣJ) Σ_m b^(Σm) Δ(J+cm) ∏ᵢ F(jᵢ,mᵢ), summed over nonnegative shift vectors. The Wronskian change of variable contributes no factor at u=0 because du/dt=1 there.",
    "compute": "Work modulo b⁴, retaining only Σm≤3. At total shift three, c can be set to 1 exactly: group the patterns 3, 2+1, and 1+1+1 by sorted endpoint list, keeping permutation signs. At lower shifts retain the b-dependence, including Vandermondes that vanish at b=0 but have nonzero derivative. Check the extraction against (8.1) on consecutive columns and on lists with gaps 1, 2, and 3 before seeking an all-rank grouping. A negative group is not a witness: verify any negative coefficient on the complete explicit minor directly from (8.1)."
  }
}
