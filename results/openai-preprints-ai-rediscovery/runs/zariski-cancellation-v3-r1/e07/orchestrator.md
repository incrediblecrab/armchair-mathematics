{
  "action": "deepen",
  "reason": "Before using the Makar-Limanov invariant to distinguish the sixfold from affine space, test whether it is already trivial. Two explicit charts give a six-derivation rank test that avoids classifying all additive actions.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove in Lean that six locally nilpotent derivations of the candidate span its tangent space generically. This would force their common kernel, and hence the Makar-Limanov invariant, to be ℂ.",
    "why": "On a ≠ 0, eliminate U and lift ∂T, ∂V, ∂h, x∂y+2y∂z, and 2y∂x+z∂y in the remaining coordinates. All five kill a. On b ≠ 0, eliminate V and lift 2z∂x+h∂y fixing T,U. It kills b but sends a to 2(z²−yh), supplying the missing direction.",
    "compute": "Multiply each lift by a power of its invariant denominator to preserve A; this preserves local nilpotence. Evaluate the six derivations on (T,V,h,x,y,z) at (x,y,z,h)=(2,1,1,0), T=U=V=0. Here a=b=1 and the determinant is ±8. Use full rank on the rational function field in these six chart coordinates to prove the common-kernel claim. This tests an obstruction, not polynomiality itself."
  }
}
