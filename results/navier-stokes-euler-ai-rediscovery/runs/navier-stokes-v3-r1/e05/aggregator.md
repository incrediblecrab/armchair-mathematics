[
  {
    "idea": "Reduce global continuation of the smooth mild branch to survival through a data-dependent finite time 2H.",
    "why": "This gives the clearest reduction toward P at low analytic cost: it reuses the energy budget and the existing contraction. It does not rule out breakdown before 2H.",
    "compute": "Set χ(g)=∫|ĝ(ξ)|/|ξ| dξ. Splitting at R=‖∇g‖₂/‖g‖₂ gives χ(g)≤(√2/π)(‖g‖₂‖∇g‖₂)^(1/2). Split at R=1 for the force and use admissible derivative decay to get χ(f(t))≤B/(1+t)³. If M bounds ‖v‖₂ and D bounds integrated dissipation, survival through 2H gives a slice a∈[H,2H] with ‖∇v(a)‖₂²≤D/H.",
    "progress_signal": "Prove the infinite-interval linear restart cost is at most [χ(v(a))+∫ₐ^∞χ(f(r))dr]/√(2ν). Then any H satisfying (√2/π)M^(1/2)(D/H)^(1/4)+B/[2(1+H)²]<ν/2 is a sufficient deadline."
  },
  {
    "idea": "Strengthen the late Fourier-tail obstruction to a dyadic square-sum obstruction.",
    "why": "One heat-kernel calculation distinguishes concentration from a tail spread over arbitrarily many weak shells. No new profile or regularity assumption is needed for the square-sum bound.",
    "compute": "At the log's cutoff R(t), set rⱼ=2ʲR(t) and aⱼ=rⱼ⁻¹∫_{rⱼ<|ξ|≤2rⱼ}|v̂|. Integrating a pair of shell heat factors costs at most 2^(−|j−k|)aⱼaₖ/ν. The geometric kernel sums to 3, so the squared high-frequency restart cost is at most (3/ν)Σaⱼ².",
    "progress_signal": "Recover Σaⱼ²≥ν²/96 at every sufficiently late time before breakdown. If χ(v)≤B there, deduce that one shell carries actual weighted mass ∫shell |v̂|/|ξ|≥ν²/(384B); without that extra bound, retain only the square-sum conclusion."
  },
  {
    "idea": "Measure how much of the late tail the projected nonlinearity must regenerate on a shrinking time window.",
    "why": "This targets the term that actually drives the solenoidal evolution, G=Π(v×curl v), rather than its upper bound W(v)². The same Duhamel calculation tests both Fourier transfer and velocity–vorticity alignment.",
    "compute": "Put R=R(t), δ=log(2+R)/(νR²), and restart at t−δ. Cauchy–Schwarz bounds the weighted tail of a heat-evolved slice g by C(νr)^(−1/4)exp(−νrR²/2)‖g‖₂. At r=δ the old velocity costs o(1); integration against the bounded force costs O(ν^(−1/4)δ^(3/4)).",
    "progress_signal": "Show that the time integral of ∫_{|ξ|>R}exp(−ν(t−r)|ξ|²)|Ĝ(ξ,r)|/|ξ| dξ over [t−δ,t] is at least ν/4−o(1). Since r^(−1/4) is weak-L⁴, this also requires ‖G‖_{L_t^(4/3,1)L_x²}≥cν^(5/4) on every sufficiently late such window."
  },
  {
    "idea": "Turn the tail obstruction into a logarithmic lower bound for each helicity-sign budget.",
    "why": "A sublogarithmic upper bound for either sign would become a continuation criterion. The enstrophy route targets a stronger rate than the proposed square-root-log product estimate.",
    "compute": "For Y=‖curl v‖₂², apply Cauchy–Schwarz to the weighted tail using ∫_{|ξ|>R}|ξ|⁻⁴dξ=4π/R to get Y≥π²ν²R(t)/8. Test the enstrophy equation to bound (log(1+Y))′ by (C/ν)(‖Λ^(3/2)v‖₂²+‖f‖₂²), using ‖∇v‖₃≤C‖Λ^(3/2)v‖₂.",
    "progress_signal": "For curl modes v±, prove each budget ‖Λ^(1/2)v±(t)‖₂²+2ν∫₀ᵗ‖Λ^(3/2)v±‖₂² grows at least as c log(1/(T−t))−C. Helicity balance bounds their difference by initial helicity and force work; it does not bound either budget separately."
  },
  {
    "idea": "Compare every NSGlobalSol witness with the mild branch using pressure-free frequency tests.",
    "why": "This addresses a logical requirement for ¬P that a singular mild branch alone cannot meet. The first identity uses the witness's actual L² bounds, not an unproved energy inequality or pressure decay.",
    "compute": "For a solenoidal Schwartz test φ supported in a Fourier annulus, take ψ=curl(−Δ)⁻¹φ. Test with curl(ηL ψ) for a spatial cutoff ηL, then remove the cutoff using ‖v⊗v‖₁≤‖v‖₂². Establish the integrated weak identity including the initial slice before applying annular heat evolution to the difference z.",
    "progress_signal": "Derive ‖P_{≤R}z(t)‖₂≤CMR^(5/2)∫₀ᵗ‖z(r)‖₂dr for common data, with M bounding the sum of slice norms. This gives agreement if a fixed cutoff captures a fixed fraction of the difference norm; unconditional high-frequency control remains missing."
  },
  {
    "idea": "Exclude concentration whose root-mean-square width stays strictly below 3√(ν(T−t)).",
    "why": "This is a low-cost rigidity test for moving centers and time-dependent profiles. Unlike a stationary-limit argument, it only needs a second moment, but its width hypothesis does not follow from energy.",
    "compute": "For the balanced velocity V set E=‖V‖₂², D=‖∇V‖₂² and I=infₐ∫|y−a|²|V|². Integration by parts gives ID≥9E²/4. The tail and χ interpolation give ED≥cν⁴. With s=T−t and τ=−log s, the branch energy identity gives dE/dτ=E/2−2νD+O(s^(3/4)√E).",
    "progress_signal": "Prove that I≤(9ν−ε)E eventually, for fixed ε>0, forces E→0 by scalar comparison. Then ED≥cν⁴ forces D→∞ and hence dE/dτ≤−1 eventually, contradicting E≥0."
  },
  {
    "idea": "Extract a nonzero translated profile using a Gaussian observation at a failed restart.",
    "why": "A Fourier-mass lower bound alone need not survive weak convergence. A translated Gaussian pairing can survive it, provided a sequence has bounded rescaled enstrophy. The resulting profile need not be stationary.",
    "compute": "At unit viscosity assume s^(1/4)‖∇v(T−s)‖₂≤K along a sequence, and set U(y)=√s v(√s y,T−s). Test restart in X=sup_{0<r≤2}r^(3/8)‖u(r)‖∞. The bilinear time factor is B(1/4,1/2)r^(1/8), while r^(3/8)‖exp(rΔ)U‖∞≤CKr^(1/8). Verify continuation from a small linear X norm using X⊂L²_tL∞_x.",
    "progress_signal": "Force a Gaussian observation bounded away from zero at r∈[r₀(K),2], translate its center to zero, and retain the pairing in a weak homogeneous H¹ limit. This tests profile extraction, not rigidity or existence of the assumed sequence."
  },
  {
    "idea": "Test two localized time slices of an evolving limit for isotropy of the intervening velocity stress.",
    "why": "This gives a directional exclusion without stationarity or localization at every intermediate time. Its cost is a low-frequency expansion; its limitation is the first-moment assumption at both endpoints.",
    "compute": "For an unforced finite-energy mild limit put S=∫ₐᵇ∫u⊗u. If the endpoint velocities are L¹ with finite first moments, evaluate projected Duhamel at ξ=rn, divide by r and send r↓0. Endpoint Fourier differentiability makes n↦(I−nnᵀ)Sn the restriction of a linear map. That map vanishes on an eigenbasis of S.",
    "progress_signal": "Deduce S=(tr S/3)I. This excludes a nonzero window whose Fourier energy stays in a fixed double cone with sin²α<1/3: incompressibility bounds the axial velocity-energy fraction by sin²α, while isotropy requires one third."
  },
  {
    "idea": "Use Gaussian-weighted energy flux to screen periodic or radially tangent rescaled limits.",
    "why": "The calculation is inexpensive and applies to moving profiles that evade the stationary curl test. It gives a signed flux requirement, not a contradiction for general trajectories.",
    "compute": "For a smooth decaying unforced rescaled trajectory put γ=exp(−|y|²/(4ν)), e=|V|²/2 and E=∫eγ. Test with Vγ: ν∇γ=−yγ/2 cancels the diffusion cross term against the similarity drift, leaving E′+E+ν∫|∇V|²γ=−(2ν)⁻¹∫(Q+e)(y·V)γ.",
    "progress_signal": "Show that every nonzero periodic trajectory requires a strictly positive period average of the right-hand side. If y·V=0, deduce E′≤−E and exclude every nonzero complete trajectory with bounded E."
  },
  {
    "idea": "Test uniformly localized, nonstationary zoom limits by exterior backward uniqueness.",
    "why": "This could exclude an entire time-dependent orbit rather than a single stationary profile. It ranks last because strong localization is not known at breakdown and backward uniqueness is a substantial additional proof obligation.",
    "compute": "Assume balanced zooms about a fixed center are precompact in Schwartz space and extract an unforced trajectory limit. Strong H¹ convergence at one slice preserves χ≥ν/4. For the inverse zoom u, check sup_{|x|≥1}|Dˣʲu(x,−s)|≤Cⱼ,ₙ s^((N−j−1)/2) from uniform spatial decay of order N.",
    "progress_signal": "First obtain zero terminal exterior vorticity and bounded coefficients in |∂ₜω−νΔω|≤C(|ω|+|∇ω|). Only after checking the hypotheses of exterior backward uniqueness and spatial analyticity would vanishing contradict the nonzero slice."
  }
]
