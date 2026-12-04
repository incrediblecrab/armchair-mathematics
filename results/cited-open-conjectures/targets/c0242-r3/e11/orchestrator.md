{
  "action": "deepen",
  "reason": "At the first open dimension, 8279, the known zeros force both 17-layer ends and a 14-layer central block to vanish. This reduces the 4129 join to matching 1,024 boundary assignments against 256 central assignments, without assuming reflection symmetry.",
  "hypothesis": {
    "idea": "Use the blocks of forced zeros to exhaust the unrestricted profiles at n=8279.",
    "why": "Let B(t)=F(8263+t)−F(t) for 0≤t≤16. Its four vanishing 13th differences give an interpolant of degree at most 12. The known end zeros give B(t)=0 at 0–3, 6–10 and 13–16: thirteen roots, so B is identically zero. This also clears layers 11 and 12 and their reflections. Now 8276=2·4133+10, so the end zeros imply that the four 10th differences of F on [4133,4146] vanish modulo 4133. Their magnitudes are at most 512, so they vanish exactly. Both length-13 windows therefore have zero 12th difference; modulo 13 this says each window is homogeneous. They overlap and F(4139)=0, so the entire block is zero.",
    "compute": "For s=4129 impose the four congruences Δ₁¹⁸Δₛ²F(t)=0 mod s, t=0,1,2,3. Only layers 17–21 and their reflections remain unknown in the outer bands; only eight bits remain unknown in [4129,4150]. Match the four-residue vectors, retain every match, and propagate them through the remaining prime joins. Accept a counterexample only with an explicit nonconstant profile and exact M₀=M₁=M₂=M₃=0; report exclusion only if every branch closes."
  }
}
