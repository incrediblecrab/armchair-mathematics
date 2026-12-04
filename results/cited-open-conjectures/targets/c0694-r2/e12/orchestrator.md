{
  "action": "deepen",
  "reason": "The five-pin packet at n=16 passes every two-image balance, but a global tiling would also force it to be uniform on unordered four-sets. This gives an exact test on the existing 166,320 centers before attempting another extension.",
  "hypothesis": {
    "idea": "Test whether any collision-free five-pin packet with the recorded H=PΓL(2,8) and K of order 55 has the Fourier support required of a restriction of a global complement.",
    "why": "Fix five images and prescribe the unordered image of four more labels. The word projection has block sizes (7,4,1,1,1,1,1). Its Gram margin is 27−24=3, so the transposition operator is invertible and every such fiber must contain exactly 7!4!/(2·120)=504 even centers. More generally, the global even-center indicator has only trivial, sign and zero-content Fourier components. By branching, its restriction to S₁₁ can use a nontrivial, nonsign shape μ only if μ is contained in some zero-content λ⊢16.",
    "compute": "First count all four-set image fibers of the two published seeds; report an explicit input set, output set and count if any differs from 504. Then enumerate H\\S₁₁/K and impose the forbidden S₁₁ character projectors as exact linear equations on binary orbit choices, together with size 166,320 and disjoint internal transposition products. If feasible, try gluing two such packets sharing four pins, checking cross-packet collisions. If infeasible, distinguish exclusion of this symmetry family from exclusion of a tiling."
  }
}
