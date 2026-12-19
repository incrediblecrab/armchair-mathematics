{
  "action": "deepen",
  "reason": "The length-22 Golay quotient already has a strict endpoint drop. Changing its distance relation did not move that drop inward, but changing one parity check can alter both the last layers and the second eigenvalue. This gives a finite search around the two strongest near misses without assuming the new graphs are distance-regular.",
  "hypothesis": {
    "idea": "A binary code obtained from the length-22 or length-23 Golay code in the log by replacing one parity check may have a distance-regular coset graph whose interior score beats both endpoints.",
    "why": "Every same-dimension replacement has the form C′ = H + ⟨v⟩, where H has index two in C and v lies outside C. For each H, one distance table on the cube modulo H determines the layers for every replacement, so the search need not sample codes at random.",
    "compute": "Enumerate H up to coordinate automorphisms of C, then v+H up to the stabilizer of H. Also test H itself. For each replacement use d_C′(x) = min(d_H(x), d_H(x+v)); require distinct nonzero unit generators and diameter at least five. Check inward, same-layer and outward neighbor counts at every coset relative to zero; translation then certifies distance-regularity. For each survivor recompute θ₁ = n−2 minwt(C′⊥∖{0}) and the exact cosine scores. Report a counterexample only with a generator matrix, its intersection array, and strict score differences against both endpoints."
  }
}
