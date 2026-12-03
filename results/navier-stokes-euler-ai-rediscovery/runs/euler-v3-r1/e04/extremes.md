{
  "reduction": "Neither Lean conclusion is proved. Analytically, one compactly supported smooth solenoidal datum suffices for the following negative test. For its classical solution U, put L = ‖U(0)‖₂ = ‖U(t)‖₂ and Ω(t) = ‖curl U(t)‖∞, with Ω(0)>0. Let t_n be the first time Ω reaches 2ⁿΩ(0), and d_n = t_{n+1}−t_n. If every level is reached and ∑ 2^(3n/5)d_n < ∞, this datum contradicts P, using the compact-vorticity uniqueness argument in the log. Indeed, splitting Biot–Savart at radius R gives ‖U‖∞ ≤ C(RΩ + R^(−3/2)L): on the far part transfer curl from U to the cutoff kernel and use Cauchy–Schwarz. Optimizing gives ‖U‖∞ ≤ C L^(2/5)Ω^(3/5). The stated sum therefore bounds total particle displacement up to the finite limit of t_n. All vorticity stays in one fixed ball, where its unbounded maxima contradict smoothness of any agreeing global solution.",
  "extreme_profiles": "Beale–Kato–Majda requires ∑ 2ⁿd_n = ∞ at a finite endpoint, since Ω ≤ 2^(n+1)Ω(0) during stage n. Thus for d_n comparable to 2^(−γn), the window 3/5 < γ ≤ 1 would give a localized counterexample; γ > 1 is impossible. At γ = 3/5, an extra factor (n+1)^(−p) suffices for localization if p > 1. Slower cascades are not excluded: the energy estimate then fails to locate the maxima. The exponent 3/5 is sharp for that spatial estimate, since λ^(3/2)U(λx) preserves L and scales velocity and vorticity maxima by λ^(3/2) and λ^(5/2). This rescaling is not a cascade on one solution. For P, it would suffice to prove for every admissible datum that reaching all levels takes infinite total time; classical continuation and energy conservation would then give the required solution with E = L²+1.",
  "families": [
    {
      "idea": "Pin the potential singularity to one material circle in the symmetry plane of an axisymmetric flow with swirl.",
      "why": "Reflection symmetry keeps the circle at z=0, and its angular momentum g = rUθ is conserved. At its radius r, g = ∫₀ʳ sωᶻ(s,0,t) ds. Thus some point within r of the origin has |ωᶻ| ≥ 2|g|/r². No estimate on distant maxima is needed.",
      "compute": "Start with meridional streamfunction ψ = a r²zχ(r²+z²), Uʳ = −ψ_z/r, Uᶻ = ψ_r/r, and Uθ = b rχ, with a,b>0 and a smooth compact cutoff equal to one near the initial circle. At successive first crossings of r_j = 2^(−j)r₀, compute the time average h_j of −Uʳ/r along that circle. The crossing duration is exactly log(2)/h_j, even with intervening outward excursions.",
      "progress_signal": "Establish every crossing on the same classical branch with ∑ 1/h_j < ∞. This would force vorticity blowup at points converging to the origin for one admissible datum."
    },
    {
      "idea": "Test the shrinking circle against the centrifugal pressure barrier.",
      "why": "With y = −rṙ and H = r³∂ᵣp evaluated on the circle, radial momentum gives the exact identity r²ẏ = H−g²−y². The deciding pressure quantity is signed; a large pressure-gradient norm is not enough.",
      "compute": "Compute H from the pressure kernel ∇∂ᵢ∂ⱼ(−Δ)⁻¹ acting on UᵢUⱼ. The contribution from distances greater than d is bounded by C L²r³/d⁴. In units r₀=1, choosing d=√r makes this O(L²r), so only the shrinking near region can supply an order-one pressure surplus.",
      "progress_signal": "Bounds A² ≤ H−g² ≤ B² with 0<A≤y(0)≤B trap y in [A,B]. Since d(r²)/dt = −2y, crossing durations would then be comparable to 4^(−j) if the bounds and classical branch persist through every stage. Conversely, H ≤ g²−ε on a terminal inward leg rules out collapse: it gives r̈ ≥ ε/r³, which exhausts the inward radial kinetic energy before r reaches zero."
    },
    {
      "idea": "For the positive direction, estimate vortex stretching only at vorticity maximizers.",
      "why": "Almost everywhere, (log Ω)′ is bounded above by the maximum of ξ·DU ξ over maximizing points, with ξ = ω/|ω| there. An upper bound on this scalar suffices; an estimate on the entire velocity gradient is unnecessary.",
      "compute": "Split its Biot–Savart kernel at fixed radius R. The outer term is bounded by C L R^(−5/2) after transferring curl to the kernel. On each inner dyadic annulus A centered at the maximizer, the contracted term is bounded by C times the average of |ω(y)×ξ| on A. Retain the signed annular terms where this absolute bound loses cancellation.",
      "progress_signal": "An upper bound C[1+log(1+Ω/Ω(0))] for the summed stretching, with C controlled by the datum and finite horizon independently of n, would give d_n ≥ c/(n+1) and preclude finite-time accumulation. No such all-data bound, nor a pressure surplus persisting through a collapsing cascade, is established here."
    }
  ]
}
