{
  "action": "deepen",
  "reason": "At n=18, eight occupied heights is the smallest unresolved case. The triple-score inequality can prune partial mod-3 assignments before all eight rows are refined.",
  "hypothesis": {
    "idea": "Test whether any eight-height profile with maximum row size 5, 6, or 7 can survive as the selected direction of a 37-point counterexample.",
    "why": "Let w(s)=108[18|s]−36[9|s]−24[6|s]+8[3|s]−3[2|s]+1 and K(s,r)=Σ_{a=0}²w(s+6ar). Summing K over 18-subsets, with s their height sum and r their horizontal sum mod 3, gives the triple score H. The selected direction requires 3S(y)≤H≤0. For unrefined rows, the height sum of each subset is already determined; only three values of r need to be bounded.",
    "compute": "Enumerate affine height-profile orbits passing S(y)≤0 and the row tests. Refine rows by horizontal residue mod 3, largest first. Let D(j,s,r) count j-subsets of refined rows and B(k,t) count k-subsets of remaining rows by height sum. For each j,t compute F(u)=Σ_{s,r}D(j,s,r)K(s+t,r+u). Sum B(18−j,t) times min_u F(u) for a lower bound on H, and use max for an upper bound. Prune only if this interval misses [3S(y),0]; at a leaf the interval is exact. Apply row-sumset tests and then mod-6 refinement to survivors. Report a counterexample only with all 37 coordinates and an independent integer group-ring count N=0."
  }
}
