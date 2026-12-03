{
  "action": "deepen",
  "reason": "The three Golay quotients are the only observed graphs with a strict endpoint drop. Appending check coordinates can increase the diameter by one or two, making the old winning distance interior. Unlike the fixed-length replacements, this gives a targeted way to test whether that lead survives.",
  "hypothesis": {
    "idea": "Some one- or two-coordinate extension of a Golay parent code has a distance-regular coset graph in which the old winning distance beats both new endpoints.",
    "why": "For a parent code C and a linear map f:C→F₂ᵗ, let C_f={(c,f(c)):c∈C}. Puncturing the appended coordinates projects its coset graph onto the parent. Every parent path lifts, and at most t appended-coordinate steps correct its endpoint, so the new diameter D satisfies d≤D≤d+t. This controls the diameter without assuming the cosine scores are preserved.",
    "compute": "For each of the three explicit parent codes, enumerate f for t=1,2 up to parent coordinate automorphisms and swaps of appended coordinates. Include repeated and zero functionals; do not require a one-coordinate intermediate to be distance-regular. First discard extensions for which the number of distinct nonzero weights in C_f^⊥ lies outside [d,d+t]: that number must equal D for a distance-regular binary coset graph. For survivors, check simplicity and exact neighbor counts in the distance layers about zero (translation suffices). Recompute θ₁ and S_i from each surviving array. Report a counterexample only with explicit f and an interior i satisfying i²S_e−e²S_i>0 exactly for both e=D−1 and e=D."
  }
}
