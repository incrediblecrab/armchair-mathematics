{
  "action": "deepen",
  "reason": "Test all exterior harmonic lifts at once rather than canceling one more moment. The radial component of curl annihilates both pressure gradients and every lift acceleration, regardless of spherical harmonic degree. It can still detect the interaction of a core pressure jet with vorticity in the gluing annulus.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Add a fixed smooth tangential, divergence-free annular velocity b to the scaled planar core packet. Choose the exterior potential to match the packet’s leading harmonic pressure jet. Test whether the cutoff leaves a radial curl term that no higher multipole acceleration can cancel.",
    "why": "For n=x/|x|, every Tβ∇H has tangential part equal to a spherical gradient, so n·curl(Tβ∇H)=0. But Tχb=χb has the extra vorticity χ′ n×b. Its interaction with a matched harmonic velocity jet h predicts the term χ′ n·curl((h·n)b).",
    "compute": "At t=0, extract the order-λ harmonic part h of uₜₜ from the packet’s stress derivative. Compute n·curl(∂ₜ²G) on the annulus, including diffusion and both convection terms. Test its λ-normalized limit against a fixed annular function after choosing b with nonzero predicted pairing. A nonzero limit would obstruct uniform jet control for this matched lift, not prove blowup for one datum."
  }
}
