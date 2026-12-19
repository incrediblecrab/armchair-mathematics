{
  "action": "deepen",
  "reason": "Test nonspherical coatoms in affine B₃. None of the 897 zero-defect pairs in the spherical sample lay below positivity, but a coatom cut can remove different numbers of reflection neighbors at adjacent vertices. In affine G₂, such cuts exposed behavior the spherical search missed.",
  "hypothesis": {
    "idea": "Some coatom w of one of the 146 tested spherical B₃ tops H has a zero-defect base x whose upward reflection neighbors all have zero defect, but one of its covers has a positive upward neighbor.",
    "why": "For v ≤ w, let b(v) count its reflection neighbors in I_H outside I_w. Then q_w(v) = q_H(v) + 1 − b(v). Thus a cut makes v zero exactly when b(v) = q_H(v) + 1, while a vertex z stays positive if b(z) ≤ q_H(z). The spherical computation did not test these boundary counts.",
    "compute": "Take J empty. For each H, build its full reflection graph once: deleting each letter of a reduced word for each vertex gives all its downward neighbors, including noncovers. For every coatom w, restrict to I_w and compute b. Mark D, the zero vertices with a positive upward neighbor, and U, the remaining zeros. Test every cover x → y from U to D; the saturated-chain criterion makes this exhaustive for each cut. For a hit, report reduced words for w, x, y and a positive neighbor z > y, together with the complete upward-neighbor list at x and exact degrees recomputed by subwords. If there is no hit, report the number of distinct cuts and how many had D nonempty."
  }
}
