{
  "action": "deepen",
  "direction": "notP",
  "reason": "An explicit local steady Euler core passes both the interval-resonance test and the signed ring constraint. Test whether it supports an actual linearized Euler wave with the required torque; resonance alone does not produce one.",
  "hypothesis": {
    "idea": "Set s=(r²−1)/2, ρ²=s²+z² and L=√(1/4−ρ²). On ρ<1/2 take cylindrical velocity U=(−z/r,L/r,s) and pressure p=r²/8+z²/2. Its trajectories satisfy ṡ=−z and ż=s, so ω=1. The mean azimuthal drift is Ω=L/√(1−4ρ²)=1/2 on every orbit. At the ring (r,z)=(1,0), H=−2I. Thus (n,k,j,λ)=(1,−1,1,1/2) gives both nλ=kΩ+jω and k(nλ−kΩ)=det H/tr H=−1.",
    "why": "The Cartesian pressure Hessian is the constant matrix diag(1/4,1/4,1), and every particle returns after time 4π. This makes the resonant return equations explicit without assuming a periodic displacement exists. The core is local; it is not a counterexample.",
    "compute": "Derive the 4π return equations for the (n,k)=(1,−1) harmonic, retaining the pressure perturbation, incompressibility and smoothness across ρ=0. Decide whether the averaged torque density b=⟨W·∇(rWθ)⟩ can be negative at the ring, as J=−∫_{L>a}b requires. If it can, test the full flux identity on an interval of levels rather than only its ring limit."
  }
}
