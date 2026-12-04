{
  "action": "deepen",
  "direction": "notP",
  "reason": "Target vorticity growth at a fixed symmetry point rather than collapse of a material circle. Axial stretching can make a derivative diverge at the origin without any particle of nonzero angular momentum reaching the axis.",
  "hypothesis": {
    "idea": "For smooth compactly supported axisymmetric data with equatorial reflection, let J(t) be the axial derivative of the flow map at the origin. Symmetry and Euler give J(0)=1, J''=-p_zz(0,t)J, and ω_z(0,t)=ω_z(0,0)J. Choose J'(0)>0 and ω_z(0,0)≠0. Seek a cumulative lower bound on axial pressure work, not a pointwise sign for p_zz.",
    "why": "The exact identity is J'(t)²−J'(0)²=−2∫₀ᵗ p_zz(0,s)J(s)J'(s) ds. If the right side is at least c(J(t)⁴−1) on every prefix where J'>0, with 0<c≤J'(0)², then J' cannot first vanish and J'≥√c J². This forces finite-time divergence and does not assume even the first doubling.",
    "compute": "For a solenoidal cutoff of the rotating affine core, write p_zz(0,t) using the pressure Poisson kernel, retaining its local term. Split the core and exterior contributions and integrate them against JJ' along the same evolution. Test whether the exterior contribution can be absorbed through the first doubling with constants that persist after rescaling. An initial pressure sign or an estimate only at completed doublings does not suffice."
  }
}
