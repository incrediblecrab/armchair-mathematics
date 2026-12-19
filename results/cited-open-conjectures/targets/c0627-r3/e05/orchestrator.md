{
  "action": "deepen",
  "reason": "Test the unrestricted case (q,r,k)=(3,5,5). A 25-term counterexample would force one of its 121 hyperplane directions to have a sharply negative Fourier contribution. This gives an exact filter before searching any point configurations and reduces the surviving searches to three parallel copies of C₃⁴.",
  "hypothesis": {
    "idea": "Every 25-term sequence in C₃⁵ has a 15-term zero sum. Search for a failure by fixing a direction that must witness the Fourier deficit, rather than assuming a particular support or multiplicity pattern.",
    "why": "For a direction with fibre sizes (a,b,c), let B(a,b,c)=2 Re([z¹⁵](1+z)ᵃ(1+ωz)ᵇ(1+ω²z)ᶜ), where ω is a primitive cube root of unity. Character orthogonality gives 243N₁₅=3,268,760+ΣB over the 121 directions. Thus N₁₅=0 forces at least one integer B≤−27,015. Since 15 is divisible by three, B is invariant under permuting the fibres.",
    "compute": "Enumerate sorted triples a+b+c=25 in exact Eisenstein arithmetic and retain only B≤−27,015. Normalize that direction to the last coordinate. Within each surviving triple, build the three rank-four layers up to affine symmetry, tracking attainable sums by selected length. Prune as soon as layer lengths i+j+l=15 with i≡j≡l mod 3 admit three sums adding to zero in C₃⁴: those conditions are necessary and sufficient. For any survivor, output all 25 terms with multiplicities and independently recompute the unrestricted integer coefficient N₁₅."
  }
}
