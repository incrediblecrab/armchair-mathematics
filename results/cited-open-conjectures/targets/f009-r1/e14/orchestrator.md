{
  "action": "deepen",
  "reason": "Target C4 with a nonintegral involution slice. Write D, Y, X for the numerator traces at 1, g², g. If H = P_{g²} is integral, it inherits the face hypothesis. For the four-cycle action below, Y = (1+t)² h*(H) and X = (1+t²) φ_H(g). Clarke’s order-two theorem on H gives Y_i ≥ |X_i|; applied to g² on P it gives D_i ≥ |Y_i|. Thus a counterexample in this family requires a fractional vertex of H.",
  "hypothesis": {
    "idea": "Let g cycle four binary coordinates and fix height. Test five-dimensional hulls with two layers at heights 0 and 1, each an arbitrary nonempty union of the six binary C4-orbits. Then test the same end layers at heights 0 and 2 with A = conv(0, (1,1,1,1), e₀, e₁, e₂, e₃) inserted at height 1.",
    "why": "A passes the face test but has the fractional g²-slice vertex (e₀+e₂)/2. Its three traces are exactly D = Y = X = 1+t+t²+t³, so its sign multiplicity is zero in every degree. Independent layers test whether that equality can break toward a deficit without preserving a forbidden face.",
    "compute": "There are 2,016 unordered end-layer pairs per screen. Discard lower-dimensional hulls and integral H. For each survivor, certify a whole-stabilizer lattice witness on every required face orbit, including P. Count fixed lattice points through dilate 4 and multiply the three series by (1−t)⁶, (1−t)²(1−t²)², and (1−t)²(1−t⁴), respectively. The exact failure test in degrees 2–4 is D_i+Y_i < 2|X_i|; the failing multiplicity is (D_i+Y_i−2|X_i|)/4."
  }
}
