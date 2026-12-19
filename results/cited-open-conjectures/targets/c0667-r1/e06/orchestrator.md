{
  "action": "deepen",
  "reason": "The missing doubled-branch cases at orders 31 and 33 provide an exhaustive check on a bound that could scale beyond enumeration. The key is to charge a misplaced leaf for both its effect on the limb radius and its effect on root mass.",
  "hypothesis": {
    "idea": "Every non-comet obtained by doubling a rooted limb through a new center loses. Group limbs by order h, distance d from the root a to a maximum Perron entry p, and number s of off-path vertices not adjacent to p.",
    "why": "Let r be the limb radius and m the squared root entry of its unit Perron vector. Interlacing gives λ₂=r; a two-dimensional Rayleigh quotient gives g≥(√(r²+8m)−r)/2. For R≥max(2,r), put S₀=1, S₁=R, Sᵢ₊₁=RSᵢ−Sᵢ₋₁. The entry at path position i from a is at most Sᵢ√m. The two bipartition classes have equal squared mass, and at most s off-path vertices are in p's class. Thus m≥L=1/[2(sS_d²+Σ Sᵢ²)], summing over 0≤i≤d with i≡d mod 2. A whole bucket loses if 2L>G₂ₕ₊₁(R+G₂ₕ₊₁).",
    "compute": "Bound R using small explicit families: root the limb at p, keep the a–p path, and reattach to p all but min(s,2) of the off-path vertices whose parent is not p. Evaluating the original Perron vector shows these simultaneous moves cannot lower the radius. Take a certified upper bound over the resulting shapes. Test the bucket inequality first at h=15,16 and resolve every survivor there by exact isolation of the limb and doubled-tree Perron roots. Then sweep h≤99, retaining a third unmoved parent edge only in unresolved buckets. Report which buckets remain open; a failed bound is not a counterexample."
  }
}
