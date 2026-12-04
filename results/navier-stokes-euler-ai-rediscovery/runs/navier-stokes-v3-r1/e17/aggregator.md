[
  {
    "idea": "Certify a Fourier-truncated trajectory only through the restart deadline 2H, counting every discarded mode.",
    "why": "This gives a finite test for general admissible data. Unlike a retained-mode energy calculation, it charges the trial for convection generated outside its support.",
    "compute": "For the sharp cutoff P_N and its trial w, set R_N=(I−P_N)Π[f−div(w⊗w)], with Π the Leray projection. Bound the full spacetime L⁵ defect by δ_N = ‖exp(νtΔ)(I−P_N)u₀‖₅ + Cν^(−7/10)N^(−1/2)‖R_N‖₂ on [0,2H]. The high-frequency heat kernel has L²→L⁵ operator bound C(νt)^(−9/20)exp(−νN²t/2); taking its L^(10/7) time norm gives the stated factor.",
    "progress_signal": "Replay the slab certificate and obtain a cutoff with 8K·2^m·δ_N ≤ 1, where m is the trial's actual slab count and K its bilinear constant. That certifies one datum through restart; defect decay alone does not establish passage for every datum."
  },
  {
    "idea": "Use an averaged small-L³ restart when a certified trial becomes small before 2H.",
    "why": "This is a low-cost alternative stopping test: spacetime error controls some restart slice, even though it does not control the terminal slice.",
    "compute": "On I=[a,b], let ε bound ‖u−w‖₅ in spacetime, M bound sup_I(‖u‖₂+‖w‖₂), and S=sup_I‖w‖₃. Average the fifth power of the slice error, then interpolate L² and L⁵ to obtain a time τ with ‖u(τ)‖₃ ≤ L := S+M^(4/9)ε^(5/9)|I|^(−1/9). Bound the remaining force integral using force_slice_pointwise and L³ boundedness of Π.",
    "progress_signal": "Verify 4KνCν(L+∫ₐ^∞‖Πf(t)‖₃dt)<1 with certified bilinear and heat constants Kν and Cν. This gives a global contraction from τ without estimating an endpoint Fourier tail."
  },
  {
    "idea": "Measure vortex stretching by a weighted angular integral rather than the worst neighboring angle.",
    "why": "This gives a continuation target for general flows that discounts both weak transverse neighbors and antiparallel pairs. Its first estimate requires no dynamical alignment assumption.",
    "compute": "Write a=|ω|, n=ω/a off its zeros, and Q=∬a(x)a(y)|n(x)×n(y)|²/|x−y|⁴ dxdy, with zero integrand at zeros. For N=a n⊗n, verify |N(x)−N(y)|²−|a(x)−a(y)|²=2a(x)a(y)|n(x)×n(y)|². Cauchy–Schwarz in the stretching kernel then bounds squared stretching by C Q∫a³I₁a ≤ C Q‖ω‖₂²‖∇ω‖₂².",
    "progress_signal": "Absorb the gradient term in the forced enstrophy inequality to obtain continuation if ∫Q dt is finite. The unresolved estimate is time integrability of Q, not the tensor identity."
  },
  {
    "idea": "Localize the periodic-displacement obstruction to regular angular-momentum bands near a maximizing circle.",
    "why": "This tests waves left open by the global obstruction: a resonance elsewhere cannot supply flux on a band where a periodic displacement exists.",
    "compute": "For L=rUθ, coarea gives the required inward flux J(a)=ν∫_{L=a}|∇L|dS + ½∫_{L>a}[γL−3(L−a)]dy. Differentiate at regular levels: −J′(a)=∫_{L=a}(−νΔL+γa/2)/|∇L| dS−3|{L>a}|/2. Check its positive limit at a unique nondegenerate maximum circle. On a torus band detuned from every harmonic of a finite-mode wave, invert the displacement equation mode by mode and use band-supported tests to get ∫F′(a)J(a)da=0.",
    "progress_signal": "Strictly negative required J′ on a band contradicts the local constancy imposed by displacement. This excludes waves detuned on even one such band, without assuming inversion across a resonant torus."
  },
  {
    "idea": "Compare the signed transfer required by a detected octave with an upper bound from helical frequency variances.",
    "why": "Integrating over cutoffs gives a transfer cost of order ν² on one common time window. The variance estimate provides a quantity to compare with that cost without assuming simultaneous flux peaks.",
    "compute": "At a shell detection ‖u_(λ,2λ]‖₂²≥η²ν²/λ, integrate the high-mode energy balances over λ/4≤k≤λ/2. Terminal integrated energy is at least η²ν²/8; use common damping νλ²/8 to suppress the earlier energy and bound forcing. For the upper estimate let κσ be each sector's mean radius under |ξ||ûσ|²dξ, A the total mass, V the summed unnormalized variances, and h_k=Σ_{κσ>k}uσ. Integrating the squared difference of cutoff indicators gives ∫‖P_{>k}u−h_k‖²_Ḣ½ dk≤√(AV). Use h_k·[u×(κ₊u₊−κ₋u₋)]=0 and ‖curl u−(κ₊u₊−κ₋u₋)‖²_Ḣ½=V.",
    "progress_signal": "Derive a necessary time-weighted variance cost on each sufficiently late detected octave by comparison with the η²ν²/16 flux lower bound. No summable dynamical variance budget is known here."
  },
  {
    "idea": "Screen proposed local blowups by the time regularity of their harmonic stress moments.",
    "why": "This is a low-cost exclusion test before annular gluing. A smooth surrounding annulus constrains the instantaneous core stress, even if a leading oscillation averages to zero.",
    "compute": "For harmonic h and a cutoff χ equal to one on the core with derivatives in the regular annulus, test the unforced pressure equation to get ∫χ(u⊗u):D²h = −∫pΔ(χh)−∫(u⊗u):[D²(χh)−χD²h]. Both right-hand terms use only annular data, and a time-dependent pressure gauge cancels. Start with h=x₁x₂ and compute the first mixed core–wave moment rather than the steady core moment.",
    "progress_signal": "A nonzero leading coefficient at order (T−t)^α, 0<α<1, with smaller remainder after smooth terms are removed, contradicts C¹ extension. Vanishing of that coefficient passes only this moment test."
  },
  {
    "idea": "Test genuinely resonant swirl waves by pressure torque on individual levels.",
    "why": "Unlike displacement inversion, this test still applies on a resonant band. Two level measurements can rule out every amplitude of a fixed wave shape.",
    "compute": "For a decaying periodic linearized wave set m=rWθ and recover π=ΣᵢⱼRᵢRⱼ(UᵢWⱼ+WᵢUⱼ). Test the angular equation against m times a smooth approximation to δ(L−a). Period averaging, coarea and angular integration by parts give avg∫_{L=a}π∂θm/|∇L| dS=J(a), where J is the required inward flux.",
    "progress_signal": "Find a regular level with the wrong torque sign, or two levels at which no single squared amplitude matches J. This excludes the tested shape, not all resonant waves."
  },
  {
    "idea": "Compute how generated difference modes feed back into the packets that generated them.",
    "why": "The log already excludes the prescribed isolated triad trajectory. The new question is whether leakage suppresses its critical-energy growth, not whether leakage occurs.",
    "compute": "Let J be the orthogonal packet cutoff commuting with Δ, N(v)=−Π((v·∇)v), and b=(I−J)N(v). Start full and truncated flows u,w from v=Jv. For D=(‖w‖₂²−‖Ju‖₂²)/2 verify D(0)=D′(0)=0 and D″(0)=‖b‖₂². For the retained squared Ḣ½ norm, the full-minus-truncated second derivative is instead 2⟨Λv,N′(v)b⟩; evaluate it on the phase-tuned packets.",
    "progress_signal": "Determine the critical coefficient's sign and bound the normalized third derivative on a common short interval before inferring persistence. The kinetic-energy sign alone does not determine the critical sign."
  },
  {
    "idea": "Resolve the weighted angular estimate by length scale using Poisson averages.",
    "why": "This complements the global Q criterion by identifying which scales and vorticity magnitudes contribute to stretching.",
    "compute": "Take a=|ω|1_{|ω|>1}, M_j=Pℓ*aʲ and Q_j=Pℓ*(aʲn⊗n), j=1,2. On ℓ<|x−y|≤2ℓ dominate |x−y|⁻³ by C P₂ℓ(x−y), factor P₂ℓ=Pℓ*Pℓ, and apply Cauchy–Schwarz. The annular stretching integral is then bounded by C∫√(M₂M₁[M₂M₁−tr(Q₂Q₁)]) dz.",
    "progress_signal": "Recover the bracket exactly as the weighted double average of the squared angle sine. A continuation result still needs time control of the scale sum relative to 1+‖ω‖₂²."
  },
  {
    "idea": "For a forced counterexample, seek a singular trial with smoothly extendible curl of its momentum defect.",
    "why": "A singular gradient defect can be put into pressure instead of force. This weakens the trial construction target, although no qualifying singular trial is known.",
    "compute": "On a ball put D=∂ₜu+(u·∇)u−νΔu and h(x,t)=∫₀¹D(sx,t)·x ds. Differentiate to verify D−∇h=∫₀¹s(curl D)(sx,t)×x ds. If curl D extends smoothly on the ball, this remainder does too. On the regular annulus reconstruct h−h(x*,t) from its gradient before cutting off pressure; the radial remainder alone need not decay at infinity.",
    "progress_signal": "Produce a divergence-free singular trial satisfying both the curl and annular extension tests. Localization, admissibility and exclusion of every alternative global solution would still be required for answer_notP."
  }
]
