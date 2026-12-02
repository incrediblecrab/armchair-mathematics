{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the rank-five binary census makes one more rank-six test tractable: reuse its orbit representatives as irregular hyperplanes at infinity. Rank six still has a quadratic Γ, so failure can be certified by one integer discriminant.",
  "hypothesis": {
    "idea": "Let V=F₂⁵, let D be any spanning subset of V∖{0}, and let W be a three-dimensional subspace of V. Test the binary matroid with columns (0,d) for d∈D and (1,v) for v∈V∖W.",
    "why": "The 24 affine points span rank six. Their missing affine flat has direction W, whose placement relative to D changes the flat incidences. Neither the full-hyperplane search nor the rank-five census tested this interaction. There are only 1326·155 pairs before stabilizer reduction.",
    "compute": "For each census representative D, enumerate W up to the stabilizer of D. Solve QH*=C at x=0,1,2 on the flat lattice and recover a,b,c exactly from H*=(1+x)⁵(a+bz+cz²), z=x/(1+x)². Test b²−4ac directly. For a negative value, publish D and a basis for W in five-bit notation, then independently recompute H* by Möbius inversion and Definition 2.4. If all pass, report the orbit count and minimum b²/(ac) for ac>0 as a family exclusion, not a proof of the conjecture."
  }
}
