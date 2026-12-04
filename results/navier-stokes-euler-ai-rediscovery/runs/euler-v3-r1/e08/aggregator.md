[
  {
    "idea": "Exclude nonzero axisymmetric ancient limits at the energy-preserving scale under a Type-I vorticity bound.",
    "why": "Highest payoff for moderate cost: the target is a time-dependent limit, not just a stationary profile. The argument needs neither a uniform second-derivative bound nor decay of a rescaled profile.",
    "compute": "For uλ(y,s)=λ^(3/5)u(λ^(2/5)y,T+λs) centered on the axis, verify Γλ=λ^(1/5)Γ, so every smooth limit is swirl-free. In an ancient limit of energy at most E with ‖ω(s)‖∞≤M/|s|, take A={x∈B_d: |ωθ/r|(x,−1)≥δ}. Backward exits before time −R cost at most E(R−1)²/(L−d)² in label volume. All other ancestors lie in B_L with r≤M/(δR), since ωθ/r is transported.",
    "progress_signal": "Prove |A|≤E(R−1)²/(L−d)²+2πL(M/(δR))². Taking L=R^(3/2) forces |A|=0; repeating at each time gives zero curl and hence zero finite-energy velocity. Extracting a nonzero smooth limit from a singular branch remains separate."
  },
  {
    "idea": "Match the collapsing affine model's pressure on an entire ball, then test the first unmatched time derivative.",
    "why": "Moderate cost, with a concrete candidate datum for a blowup investigation. The pressure reversals in the log exclude universal sign tests, not an exterior selected to give the correct acceleration throughout a core.",
    "compute": "First verify that the pressure mismatch for a compact solenoidal radial cutoff of the affine core has only harmonic degrees 0, 2 and 4 inside the ball. Add a disjoint swirl shell uθ=r h(R)√F with F=A+c₂P₃′+c₄P₅′. On the interior axis, expand its Newtonian pressure. Weighted Legendre orthogonality predicts quadratic and quartic coefficients −(12/7)c₂∫h²/R dR and −(30/11)c₄∫h²/R³ dR, with no higher terms. Increasing A preserves positivity without changing either coefficient.",
    "progress_signal": "Choose c₂ and c₄ to match the affine pressure modulo a constant on the ball by harmonicity. Then compute the discrepancy in ∂t∇p on that same datum; matching the initial pressure alone is not persistence."
  },
  {
    "idea": "Localize exterior axial pressure work over a completed stretch doubling to an intervening annulus.",
    "why": "Moderate cost. This targets the time interval left open by the short-prefix counterexamples and identifies what a single evolving exterior must supply.",
    "compute": "Fix d on the leg, h=∂zz(1/(4π|x|)), A={d<|x|<2d}, and a cutoff χ rising from zero to one across A. Check that φ=curl(χ x×∇h)/2 equals ∇h outside 2d. Testing Euler against φ gives H_far=B′−∫_A(v⊗v):Dφ, where B=∫_A v·(φ−∇(χh)), |B|≤Cd^(−5/2)‖v‖₂,A and ‖Dφ‖∞≤Cd^(−5). Integrate against JJ′, retaining both the endpoint term and the term involving (JJ′)′.",
    "progress_signal": "Benchmark the identity on the required stress budget: for v=Ax/ε on a ball, verify that the interior contributes (−61/70+2γ²/5)/ε² to p_zz, leaving −(79/70+2γ²/5)/ε² to the exterior. A bound on the signed annular contribution over an actual doubling would go beyond the initial-time tests."
  },
  {
    "idea": "Charge successive radius halvings to kinetic action across a positive volume of material labels.",
    "why": "Low cost. Unlike a single equatorial circle, this estimate uses the energy hypothesis directly and allows different particles to cross at different times.",
    "compute": "On an axisymmetric classical strip, let N_T(a) count successive first halvings of the cylindrical radius R of label a. Integrate 2|Γ₀(a)||∂t log R|≤|∂tR|²+|vθ|² on each completed leg. Sum first with a finite cap on N_T, change variables by the volume-preserving flow, and remove the cap.",
    "progress_signal": "Obtain 2 log(2)∑_{j≥1}∫_{N_T≥j}|Γ₀(a)| da≤ET. This gives a precise obstruction: a proposed finite-time cascade must either have summable weighted crossing volumes or contradict the energy bound."
  },
  {
    "idea": "Remove vortex-tube cap terms by following complete meridional turns on a material swirl band.",
    "why": "Low-to-moderate cost. This removes both an uncontrolled endpoint term and the freedom to shorten the tracked segment at each doubling. Actual closure of the three-dimensional vortex line is unnecessary.",
    "compute": "For a regular closed meridional contour Γ=g off the axis, verify that its period in X_q=ω is S(g)=∮r dℓ/|∇Γ|. Cauchy transport and rotation equivariance preserve the endpoint rotation and S(g). On a material band D of these contours, integrate by parts using ω·∇Γ=0 to get d/dt∫_D|ω| dx=−∫_D v·(ω·∇)ξ dx, with ξ=ω/|ω|.",
    "progress_signal": "Bound the absolute rate by √E‖(ω·∇)ξ‖₂,D on the same band at every doubling. Independently check that at scale √ε the rescaled period integral equals ε^(−3/2)S(g): a whole contour cannot recur with bounded rescaled radius and length and a uniformly nonvanishing rescaled swirl gradient. Neither conclusion rules out concentration on one arc."
  },
  {
    "idea": "Measure finite-circle distortion relative to the infinitesimal core so the common pressure Hessian cancels.",
    "why": "Low algebraic cost. This distinguishes loss of coherence within a core from reversal of the affine motion of the entire core.",
    "compute": "Start with an affine plateau of angular speed c. Put L=J^(−1/2), r=dLw for the equatorial circle launched at d, and dσ/dt=L^(−2). Subtract the infinitesimal radial equation to get w_σσ+c²(w−w^(−3))=−L⁴w[p_r(r,0,t)/r−p_rr(0,0,t)]. For Newtonian pressure sourced outside distance D and r≤D/2, use equatorial radial parity and a fourth-derivative kernel bound to estimate its contribution to the bracket by CEr²/D⁷.",
    "progress_signal": "For w=1+d²B+O(d⁴), verify B_σσ+4c²B=−L⁶p_rrrr(0,0,t)/6 with zero initial data. This identifies the first pressure coefficient and the near-field remainder that must be controlled along a selected branch."
  },
  {
    "idea": "Replace pointwise axial pressure work by the exact work law for an equatorial material disk.",
    "why": "Low cost. The disk is tied to an actual nonzero-swirl rim and exposes a variance penalty invisible in the central Hessian test.",
    "compute": "For rim radius R(t), set J=(R(0)/R(t))² and d=∂z uᶻ on the reflection plane. The disk area element has material rate −d and Dₜd=−d²−p_zz. Differentiate its area average to obtain J″/J=−⟨p_zz⟩−2 Var(d). Independently use the rim ODE to obtain J″/J=6(R′/R)²+2(R³p_r−Γ²)/R⁴.",
    "progress_signal": "Equate the two expressions and integrate after multiplication by 2JJ′ over a halving leg. The resulting signed disk integral is a test of pressure persistence; its sign does not follow from the initial central pressure."
  },
  {
    "idea": "Charge differential winding on a transported swirl torus to energy and locate its contribution to axial strain.",
    "why": "Moderate cost. The inner and outer equatorial endpoints have a known ordering of angular speeds even if radial motion reverses. The strain calculation distinguishes where winding occurs from how much accumulates.",
    "compute": "On regular upper arcs Γ=g>0, use X_q=ω and dx=dg dα dq. For lifted angular displacement F=∫₀ᵗg/r² dt′, check ∂qF=Δ(ωθ/r) at the same material label. Write D_g=F_inner−F_outer and K=sup|∂qF|. Since F≥0, D_g²≤2K∫F dq, while 2π∫gF dq dg equals the accumulated band swirl energy. For the reflected band, test the strain weight W=3r²z/(r²+z²)^(5/2); the generated contribution is −∫F∂qW dg dq since W vanishes at both endpoints.",
    "progress_signal": "Derive π∫gD_g² dg≤KEt without a pressure-sign assumption. To turn this into an axial-strain estimate, test the weighted integral rather than inferring a sign from endpoint winding alone."
  },
  {
    "idea": "Quantify the exterior flux needed for a shrinking swirl core to recur.",
    "why": "Moderate cost. This tests matching to an exterior without assuming a globally self-similar or rapidly decaying profile.",
    "compute": "Use ε=T−t, s=−log ε, y=(R,Z)=(r,z)/√ε, V=√ε(uʳ,uᶻ), m=εωθ f(Γ), and F′(g)=2g f(g), with F(0)=0 and f nonnegative and zero near zero. For a compact nonnegative cutoff χ on the upper quadrant, derive (∫χm)′+∫χ(R,0)F(Γ(R,0))R^(−3)dR=∫∇χ·[(V+y/2)m−e_Z F(Γ)R^(−3)]dy.",
    "progress_signal": "Check the sign on the affine core, where m=0 and vertical flux balances equatorial loss. If the cutoff moment returns, a plateau Γ≥g on [c,d] with χ=1 lasting log-time Δs requires net cutoff contribution at least Δs F(g)(c^(−2)−d^(−2))/2. Recurrence alone is not a contradiction."
  },
  {
    "idea": "Test two-snapshot shrinking recurrence with transported vorticity mass, accounting for labels that leave the observation region.",
    "why": "Low cost globally, moderate cost locally. This extends the exact-profile exclusion to an explicit discrepancy on one classical evolution, while distinguishing a global mismatch from failure of core recurrence.",
    "compute": "For W(x)=κω(a,(x−c)/λ), 0<λ<1, L=∫ₐᵇ‖Dv‖∞dt and 0<q≤1 with finite initial q-moment, combine material transport and q-subadditivity to get ∫|ω(b)−W|^q≥(exp(−qL)−λ³κ^q)∫|ω(a)|^q. For a finite-radius test at the energy-preserving scale, stop trajectories of Z=e^(−2s/5)Y on exit from B_R: over log-time S, the volume exiting from B_r is at most ES(1−e^(−2S))/(2(R−r)²).",
    "progress_signal": "Obtain a positive global error floor for sufficiently small q, then subtract the exited labels' initial q-mass before making any local claim. When only spatial L² strain control is available, test the alternative Jensen bound ‖ω(t)‖₁≥mδ exp(−m^(−1/2)∫₀ᵗ‖Dv‖₂) on initial labels of volume m with |ω₀|≥δ."
  }
]
