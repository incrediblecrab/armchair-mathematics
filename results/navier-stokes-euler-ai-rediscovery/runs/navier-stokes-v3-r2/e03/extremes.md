{
  "reduction": "Neither Lean theorem is established. The following are analytic deductions on the usual finite-H¹ strong branch before breakdown. Normalize ν=1 by w(x,s)=v(x,s/ν)/ν. One shrinking unforced core is the smallest candidate; excluding it would not settle the forced problem. Write E=‖v‖₂², Y=‖∇v‖₂², Z=‖Δv‖₂² and S=(∇v+∇vᵀ)/2. The integrated enstrophy identity is Y′/2+Z=−4∫det S+⟨f,−Δv⟩. In particular, the research log’s affine core has −4 det S=−A³: despite stretching its axial vorticity, that core contributes negatively to the integrated determinant formula. Positive net production must come from elsewhere.",
  "extreme_profiles": "At radius r=2⁻ʲ take N disjoint copies of (R/r)U((x−xₖ)/r), with U a fixed smooth compactly supported divergence-free field. Up to fixed profile factors, (E,Y,Z,‖v‖₃³)=(NR²r, NR²/r, NR²/r³, NR³). The unforced instantaneous Y′/2 is exactly NR²r⁻³(RD_U−Z_U), where D_U=−4∫det S_U. Thus multiplying packets can grow the critical norm but cannot improve the production-to-dissipation ratio. For R≈2^(αj), N≈2^(βj), energy permits 2α+β≤1, while exponential critical-norm growth requires 3α+β>0; slower divergence is also possible. Bounded full-velocity L³ excludes unforced breakdown by endpoint regularity. The remaining possibilities include increasing R, accumulation across packets or scales, and changing shape. These snapshot scalings do not establish any such evolution.",
  "families": [
    {
      "idea": "Rule out a single core that carries both the energy and an inherited material circulation.",
      "why": "On one turnover a regular high-R core can dissipate only an O(1/R) fraction of its energy, yet viscosity can change its circulation by only O(1). Across successive halvings of the radius these impose incompatible growth rates.",
      "compute": "In the unforced case let tⱼ↑T, rⱼ=2⁻ʲ and Rⱼ=√(E(tⱼ)/rⱼ)>0. Assume each stage lasts at most C rⱼ²/Rⱼ and has Y≤C Rⱼ²/rⱼ. Then E′=−2Y gives Rⱼ₊₁²≥2Rⱼ²(1−C′/Rⱼ). Suppose one material loop has length ≤C rⱼ and |Δv|≤C Rⱼ/rⱼ³ along it throughout stage j, and its circulation satisfies |Γ(tⱼ)|≥cRⱼ. Kelvin’s identity Γ′=∮Δv·dx gives |Γ(tⱼ₊₁)−Γ(tⱼ)|≤C″, hence Rⱼ=O(j+1).",
      "progress_signal": "This conditionally excludes the whole model, not just power-law growth: once Rⱼ exceeds a fixed threshold the energy recurrence forces geometric growth forever, contradicting the circulation bound. Thus Rⱼ stays bounded, and ‖v(t)‖₃≤C(E(t)Y(t))^(1/4)≤C Rⱼ excludes breakdown. The inherited loop and the stage bounds are hypotheses, not consequences of admissibility."
    },
    {
      "idea": "Measure how much energy must leave a shrinking core when it does not carry the full energy.",
      "why": "An exterior field invalidates the whole-space energy recurrence. A moving cutoff isolates exactly the term that can invalidate its local counterpart.",
      "compute": "Set e=|v|²/2 and choose a smooth cutoff χ tracking the core, with ∫χe=rⱼRⱼ² at stage endpoints. Unforced, the change in ∫χe is the stage integral of e(∂ₜχ+Δχ)+(e+p)v·∇χ−χ|∇v|². Under the local versions of the turnover and enstrophy bounds, integrated dissipation is O(rⱼRⱼ). If Rⱼ→∞ but Rⱼ=O(j) as in the loop estimate, infinitely many stages have Rⱼ₊₁/Rⱼ≤2^(1/4). On each, the tracked energy falls by at least the fraction 1−1/√2.",
      "progress_signal": "On those stages the signed cutoff terms must account for a loss of order rⱼRⱼ², not rⱼRⱼ. This gives a concrete quantity to estimate, including pressure transport and motion of the boundary. An o(rⱼRⱼ²) bound on every late stage would exclude this persistent high-R regime."
    },
    {
      "idea": "Detect a necessary concentration of signed strain in the general forced case.",
      "why": "The scalar finite-lifespan example has no strain geometry. The part relevant to growth is q=−2 det S/|S|², set to zero where S=0, rather than the largest stretching eigenvalue alone.",
      "compute": "Let Λ=max(0, sup{∫qg²−‖∇g‖₂²/2 : g∈H¹, ‖g‖₂=1}). Testing the defining bound with |S|, using 2‖S‖₂²=Y and 2‖∇S‖₂²=Z, gives Y′≤2ΛY+‖f‖₂². At finite H¹ breakdown, the standard bound Y′≤C_T(1+Y)³ also gives 1+Y(t)≳(T−t)⁻¹ᐟ². Consequently, for fixed s<T, ∫ₛᵗΛ≥¼ log((T−s)/(T−t))−Oₛ(1). Mere divergence is not enough: the budget must grow at least logarithmically.",
      "progress_signal": "If ‖q₊‖_{L³ᐟ²(B(x,2ρ))} is universally small on every ball, a bounded-overlap partition and Sobolev give Λ≤C/ρ². Taking ρ=L√(T−t) with fixed sufficiently large L shows that breakdown requires a ball violating that smallness at arbitrarily late times. Proving a cumulative Λ bound with logarithmic coefficient strictly below 1/4 would exclude finite H¹ breakdown; the energy budget gives no such estimate."
    },
    {
      "idea": "Separate pressure coupling from packet count in the fragmented regime.",
      "why": "Even arbitrarily many comparable packets need not exert substantial pressure strain on one another if their spacing d is large relative to r.",
      "compute": "For the disjoint unforced snapshots above, the remote pressure Hessian at one core is bounded by C R²r Σₖ dist(x,xₖ)⁻⁵, using the fourth derivative of the Newton kernel. For d-separated centers with d≫r, three-dimensional packing bounds the sum by C d⁻⁵ independently of N. Relative to the squared core strain scale (R/r²)², this is O((r/d)⁵).",
      "progress_signal": "Dilute packet count alone cannot provide order-one pressure-Hessian feedback at that instant. Extending the estimate through a turnover requires controlling velocity tails and newly generated intermediate scales; disjoint support at the initial snapshot does not suffice."
    }
  ]
}
