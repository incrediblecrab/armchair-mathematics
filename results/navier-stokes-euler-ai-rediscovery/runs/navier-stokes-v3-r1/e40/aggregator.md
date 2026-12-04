[
  {
    "idea": "Retain viscosity in the signed Galerkin error growth rate and certify it using a finite Fourier block plus a rigorous tail bound.",
    "why": "This merges the dissipative spectral proposals and avoids the demonstrated failure of strain-only amplification estimates. A finite-block eigenvalue alone is insufficient because low-high coupling must also be charged.",
    "compute": "For a mean-matched trial w supported below K, prove |Q_w(e)| <= Cw ||e||H^(1/2) ||e||H^(3/2), with Cw = ||w||infinity + C||grad w||3. For S = A - nu*Lambda^2/4, bound its block above N by d = 2*Cw^2/nu - nu*N^2/8. If a bounds the low block and b bounds its coupling to frequencies (N,N+K], prove sup S <= (a+d+sqrt((a-d)^2+4*b^2))/2.",
    "progress_signal": "A clean Lean quadratic-form bound yielding a computable amplification certificate that also charges the full residual. Uniform success over fixed-data trials remains open."
  },
  {
    "idea": "Merge the fixed-axis vorticity proposals into one bounded-cubic-cylinder compactness criterion.",
    "why": "The tensor deficit, pairwise angular statistic and nearly parallel vorticity conditions describe the same fixed-axis target. Start with one axis per cylinder; allowing arbitrary time-dependent axes adds measurable-selection work without first settling this case.",
    "compute": "First prove the limiting lemma: a divergence-free energy-class field with curl w = zeta*e has vanishing scaled cubic mass at small radii. Since directional differentiation of zeta vanishes, vertically average w, apply a localized planar Leray projection, and obtain a planar L4 field whose difference from w is spatially harmonic. Then use pressure-corrected compactness when min_|e|=1 integral |curl u cross e|^2 tends to zero.",
    "progress_signal": "A proved exact-alignment lemma followed by a quantitative good-radius criterion. Finding an aligned, bounded-cubic scale for an actual trajectory remains the missing dynamical step."
  },
  {
    "idea": "Keep the negative time-integrated feedback from the first discarded modes instead of bounding every interaction absolutely.",
    "why": "This isolates a genuine signed evolution cancellation, rather than another energy-only concentration estimate. It does not assume later interactions have the same sign.",
    "compute": "On a fixed torus, let h_t - nu*Delta h = -P_>N P((w dot grad)w), h(a)=0. For F = -<Lambda w,(w dot grad)h+(h dot grad)w>, split Lambda w = k*w+(Lambda-k)w. Prove integral F = -k||h(b)||2^2/2-k*nu*integral ||grad h||2^2+E, with |E| <= (2/N)*integral ||w||infinity ||grad((Lambda-k)w)||2 ||grad h||2. Keep any force tail separate.",
    "progress_signal": "A clean interval identity and a quantified radial-bandwidth remainder; then test whether the retained negative term survives additional feedback terms."
  },
  {
    "idea": "Use critical forcing cost and first exclude splitting into two regular responses at separated scales.",
    "why": "Unlike the normalized energy budget already studied, the spacetime L^(5/3) forcing cost is scale invariant. This is a concrete preliminary step toward a minimal-failure argument, not a claim that such an argument is complete.",
    "compute": "For zero-data unit-viscosity solutions u1,u2 in spacetime L5, with forces in L^(5/3), set u2,r = r^(-1)u2(x/r,t/r^2). Prove ||u1 tensor u2,r||L^(5/2) tends to zero by compact approximation and scaling. Prove asymptotic additivity of integral |f1+f2,r|^(5/3), then apply an L5 perturbation estimate to the cross-convection defect.",
    "progress_signal": "A verified two-profile decoupling and stability lemma. Arbitrary profile decompositions and exclusion of a minimal singular profile would still be required."
  },
  {
    "idea": "Combine a full linearized response correction with a viscosity-absorbed potential bound on compressive strain.",
    "why": "This merges the response and physical-space potential proposals without confusing them with the Fourier certificate. Concentrated strain can have a small form bound despite a large supremum; however, L2 error control alone cannot establish smooth continuation.",
    "compute": "Given trial w with projected residual r, solve the full linearized equation for z with source -r and verify that W=w+z has residual P div(z tensor z). For S=sym grad W, set V=(-lambda_min(S)-q)_+ and kappa=sup_x integral V(y)/(4*pi*|x-y|)dy. Prove integral V|e|^2 <= kappa*integral |grad e|^2 by a weighted Schur argument. Explicitly charge any truncation of z.",
    "progress_signal": "An audited residual identity and relative-energy estimate absorbing strain when kappa <= nu/4, followed by a demonstrated bridge to a strong-norm validation criterion."
  },
  {
    "idea": "Make the periodic Stokes-response compactness reduction into an explicit finite covering test.",
    "why": "Covering linear responses avoids the noncompactness of raw bounded forces. It also exposes the gap between successful trials on a dense set and stability neighborhoods that actually cover the entire response class.",
    "compute": "For E=sup_t ||z(t)||H1 and D=||z_t||L2_tL2_x, prove that frequency truncation at N, time interpolation with mesh delta and node quantization error q give C_t L4 error at most C*(E*N^(-1/4)+E^(3/4)*D^(1/4)*delta^(1/8))+q. Compare this covering error against rigorously validated nonlinear stability radii at the finitely many centers.",
    "progress_signal": "An explicit covering lemma and, for a specified budget and horizon, an actual certified cover. Compactness alone does not guarantee that the certificates succeed."
  },
  {
    "idea": "Merge the least-forcing-cost proposals, using an L4 endpoint as the primary continuation target.",
    "why": "Finite-dimensional optimizers satisfy an additional adjoint equation unavailable for arbitrary trajectories. L4 connects directly to the recorded periodic restart criterion; enstrophy can remain a secondary endpoint rather than a separate proposal.",
    "compute": "For fixed cutoff N and horizon H, minimize half the L2 forcing cost among zero-data Galerkin paths reaching ||u(H)||4=R. Prove attainment and endpoint nondegeneracy using path scaling. Derive -g_t-nu*Delta g+P_N[(grad u)^T g-(u dot grad)g]=0, with g(H) a scalar multiple of P_N(|u(H)|^2*u(H)).",
    "progress_signal": "A verified optimality system, followed by a coercive estimate uniform in N. Finite-cutoff attainment alone supplies no global regularity bound."
  },
  {
    "idea": "Localize the frequency-shell test at the candidate singular cylinder.",
    "why": "This repairs the loss of spatial center in a global shell test. It remains conditional on a bounded-cubic scale and does not resolve the log's obstruction to finding such scales.",
    "compute": "Rescale that cylinder to unit size, subtract the harmonic Stokes correction h, and localize v=chi*(U-h). Establish ||P_>K v||L3 <= C*K^(-1/6) from interior energy bounds. Bound the scaled low-frequency and harmonic contributions on Q_theta by C*theta and C*theta^(1/3). Choose theta first, then K, and use a terminal lower bound to extract one intermediate dyadic band on that same cylinder.",
    "progress_signal": "A quantitative cylinder-and-shell concentration lemma with cutoff commutators accounted for. A subsequent transfer or boundary-flux estimate must exploit the localization."
  },
  {
    "idea": "Merge the ring-wave proposals into a staged torque and second-harmonic compatibility test before attempting core convergence.",
    "why": "The repeated torque proposals test the same linear wave space. The number-four self-interaction is a distinct necessary compatibility condition and should be checked immediately after torque feasibility. Neither test constructs a singular solution.",
    "compute": "Use h=x^2/4+y^2+x^3/6-7*x*y^2/2+O(4), x=(r^2-1)/2, and V=(-h_y/r,(1-5*h)/r-r/2,h_x). Solve V cross (curl W+5W)=grad B and div W=0 through degree two using degree-three complex rational jets. Test the required signed torque on the full kernel, not just prescribed amplitudes. If feasible, prolong and test the closed-orbit condition integral W dot grad B dt=0 for the forced number-four correction, including orbit corrections.",
    "progress_signal": "An exact algebraic obstruction excluding this wave mechanism, or compatible torque-producing jets passing both harmonic tests. Passing finite orders gives no convergence or breakdown result."
  },
  {
    "idea": "Test a toroidal heat correction against the annular curl-dipole obstruction.",
    "why": "A toroidal correction addresses a mode that exterior potential lifts cannot cancel. It targets the recorded smooth-force gluing difficulty, but nonlinear residual regularity must remain an explicit requirement.",
    "compute": "For annular residual d(r,t)*(e cross x), solve c_t-nu*(c_rr+4*c_r/r)=-d with zero initial data and extend d by zero after T. Add eta(r)*c(r,t)*(e cross x), keeping eta zero near the protected interior. Verify the remaining linear residual is -nu*((eta''+4*eta'/r)*c+2*eta'*c_r)*(e cross x). Prove smoothness through T on the cutoff region using separated-support heat-kernel estimates for d in L2(dt*r^4 dr).",
    "progress_signal": "A rigorous linear cancellation preserving the interior, followed by an explicit regularity audit of every new nonlinear convection term. Linear smoothing alone does not produce an admissible force."
  }
]
