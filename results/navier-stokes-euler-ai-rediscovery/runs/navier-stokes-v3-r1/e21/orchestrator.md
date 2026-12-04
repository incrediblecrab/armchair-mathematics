{
  "action": "deepen",
  "direction": "notP",
  "reason": "Test whether the vorticity obstruction that killed the explicit swirl core also rules out other cores. The linearized vorticity equation gives a test on each resonant torus without requiring a common return time.",
  "hypothesis": {
    "idea": "A harmonic carrying normal velocity across angular-momentum levels must resonate with the steady velocity U and have zero frequency along its vorticity ζ = curl U.",
    "why": "Write u for the wave velocity, η = curl u, and L for angular momentum. Since UL = ζL = 0, the linearized vorticity equation gives (∂t + U·∇)(η·∇L) = ζ·∇(u·∇L). In simultaneous straightened angles, a velocity-resonant Fourier mode therefore has zero normal velocity unless its vorticity frequency also vanishes.",
    "compute": "For a double resonance with phase kθ+jφ, apply Stokes to the annulus swept out by constant-phase loops: ζ is tangent to it, so circulation is constant. For loops winding (−j,k) in (θ,φ) and a band reaching the maximal ring L=M, this predicts k C_mer(L)=2πj(L−M), where C_mer is the oriented meridional circulation. Test this identity together with velocity resonance and the steady Euler equation: either derive an incompatibility near the ring or construct a local core satisfying both identities before seeking a wave."
  }
}
