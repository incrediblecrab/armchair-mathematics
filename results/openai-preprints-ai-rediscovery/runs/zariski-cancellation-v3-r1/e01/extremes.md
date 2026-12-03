{
  "reduction": "No Lean proof of either theorem is established here. This is affine-space cancellation over ℂ: it holds for n ≤ 2, and n = 3 is the first open case. Write R = ℂ[x₁,…,xₙ₊₁]. Transporting d/dw and w gives a locally nilpotent derivation D on R and a slice s with D(s) = 1. Conversely, the slice theorem gives R = B[s] with B = ker D ≅ R/(s). Thus B is automatically finitely generated, and cancellation for this pair is equivalent to s being a polynomial coordinate. A failing slice must have degree at least three: D(s) = 1 excludes critical points, and a quadratic without a critical point has nonzero constant slope in a direction in the radical of its quadratic part, making it a coordinate.",
  "extreme_profiles": "For n = 3, minimize e = [Frac B : Frac S] over polynomial subalgebras S = ℂ[g₁,g₂,g₃] over which B is finite. The minimum δ exists and is at most deg s by generic linear projection of the hypersurface. For a generic point a of the base with maximal ideal mₐ, generic freeness gives dimℂ(B/mₐᵏB) = e·binom(k+2,3) for every k ≥ 1. The least possible cubic coefficient is therefore δ/6. It equals 1/6 exactly when B is polynomial: finite degree one forces B = S since S is integrally closed. The closest possible failure has δ = 2; failure requires the gap for every finite polynomial projection, not just linear ones. Proving P requires the analogous minimum 1/n! for every slice in every dimension.",
  "families": [
    {
      "idea": "Target the degree-two gap with the Koras–Russell family B_d = ℂ[x,y,z,t]/(x+xᵈy+z²+t³), d ≥ 2.",
      "why": "B_d is free of rank two over ℂ[x,y,t], while its known Makar–Limanov invariant ℂ[x] excludes polynomiality. Hence δ(B_d) = 2 for every d: the gap stays exactly minimal as the presentation degree grows.",
      "compute": "For each d and degree bound M, impose coefficient identities for mutually inverse maps between B_d[w] and ℂ[u₁,u₂,u₃,u₄], reducing the compositions on the hypersurface side modulo its defining equation. Solvability at each bound is an exact elimination problem.",
      "progress_signal": "One inverse pair would give an algebraic counterexample to formalize. The unstabilized invariant proves the conclusion fails for B_d; it does not prove the cylinder hypothesis."
    },
    {
      "idea": "Turn unbounded coordinate complexity at fixed input size into a counterexample criterion.",
      "why": "In four variables, the conditions deg s, deg D(xᵢ) ≤ b, Dᵇ(xᵢ) = 0 and D(s) = 1 define a finite-type parameter space T_b. These spaces exhaust all slice pairs.",
      "compute": "Inside T_b compute the constructible locus E_M where three polynomials gⱼ generate R/(s) with certificates xᵢ = hᵢ(g₁,g₂,g₃) modulo s and all gⱼ,hᵢ of degree ≤ M. This is coefficient elimination; three generators suffice because the quotient has transcendence degree three.",
      "progress_signal": "Dimension-three cancellation is equivalent to: for every b, some M has E_M = T_b. Indeed, an increasing countable constructible cover of a complex variety has a finite subcover: uncountability gives a dense open on each component, then induction handles the complement. Thus noncoverage for every M at one fixed b would suffice; increasingly difficult examples with growing b would not."
    },
    {
      "idea": "For a positive result in dimension three, find just one ambient coordinate u in ker D.",
      "why": "Then B is flat over ℂ[u] by torsion-freeness. On every fiber, adjoining s gives affine three-space. Surface cancellation gives affine-plane fibers, using separable descent at the generic point.",
      "compute": "At increasing degree bounds, impose the inverse identities for an ambient polynomial automorphism together with D(u) = 0 for one component. The proof target is existence of such a component, not a full coordinate system for B.",
      "progress_signal": "One invariant ambient coordinate rules out that slice as a counterexample: Sathaye’s affine-plane fibration theorem over DVRs and Bass–Connell–Wright patching over ℂ[u] give B ≅ ℂ[u]^[2]. Thus a failing derivation in four variables can have no ambient coordinate in its kernel."
    }
  ]
}
