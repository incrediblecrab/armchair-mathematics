{
  "action": "deepen",
  "direction": "P",
  "reason": "Pursue the affine-cover bound using only monochromatic pairs. The optimal pairing is computable by sorting two lists, so a restriction inequality can be tested exactly before attempting a uniform proof. A harmonic loss is affordable: balanced block iteration removes it.",
  "hypothesis": {
    "idea": "Within each output class, sort inputs by Hamming weight and pair the list with its reverse. Write π for this involution and B(f) = E[(n − |X| − |π(X)|)²]. Test whether ∑ᵢ[B(f) − (B(f_{i=0}) + B(f_{i=1}))/2] ≤ K·deg(f) for an absolute K.",
    "why": "Pairing preserves f and the uniform measure, so singletonSum(f) = E[f(X)(n − |X| − |π(X)|)] and singletonSum(f)² ≤ B(f). Reverse sorting minimizes B among monochromatic pairings. Dividing the proposed inequality by n and iterating restrictions would give B(f) ≤ K·deg(f)·Hₙ. On the r-fold iterate of a balanced gate, H_{nʳ} grows only linearly in r, forcing the sharp balanced bound after taking r-th roots.",
    "compute": "Compute B and every one-bit restriction cost from integer layer counts, starting with the degree-deficient four-bit tables, six-bit cubics and cyclic quintic. Track the largest signed deficit divided by degree, not just B/degree. For extremizers, compare the parent reverse matching with the two child matchings and isolate which layer-count discrepancies cause positive deficit. Formalize the pairing bound and harmonic telescoping separately from the conjectured deficit estimate."
  }
}
