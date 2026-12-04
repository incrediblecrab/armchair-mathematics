{
  "action": "deepen",
  "reason": "The fixed-correction obstruction does not cover a correction that evolves rapidly in time. The exact equation for rotation-averaged angular momentum removes pressure and puts all nonaxisymmetric transport into a quadratic flux. This gives a way to test evolving cores without bounding derivatives of the correction.",
  "direction": "bound",
  "hypothesis": {
    "idea": "In similarity variables s = −log(T−t), λ = exp(s/2), V(y,s) = u(y/λ,t)/λ and c = λ^γ, suppose q = r⟨Vθ⟩/c converges uniformly on a fixed cylinder to L = rUθ for a compactly supported axisymmetric profile with nonzero swirl. Test whether every sufficiently late unit s-interval must carry a positive lower bound on the integral of |V−⟨V⟩|⁴/c² over that cylinder. Here averaging is on cylindrical components, and the cylinder encloses the swirl support.",
    "why": "The mean velocity transports q without producing its moments. The only nonlinear source is the divergence of R = r⟨(Vᵣ′,V_z′)Vθ′⟩/c, where primes denote fluctuations. Viscosity can absorb this flux at a cost proportional to |R|², so fast oscillations alone should not let a small correction evade the obstruction.",
    "compute": "Choose the swirl sign and a level 0 < a < max L so that (q−a)₊ vanishes near the cylinder boundary and axis at late times. Test the averaged equation with (q−a)₊^(p−1) in cylindrical volume, taking p > max(2,3/γ). Check that normalization damping exceeds similarity-volume growth by (pγ−3)/(2p). Integrate over [s,s+1]: uniform convergence makes the endpoint moment difference tend to zero while the moment itself stays positive. Bound the force error using admissibility and absorb the flux by diffusion to obtain the proposed lower bound."
  }
}
