{
  "action": "team",
  "reason": "Every counterexample needs a two-step score drop: an interior winner must beat the endpoint of its own parity. The three Golay examples show only one-step drops. Test the stronger obstruction before searching more extensions.",
  "hypothesis": {
    "idea": "Test whether T_{h+2} ≥ T_h for d/2 < h ≤ d−2, and distinguish failure of this inequality from failure of the endpoint conjecture.",
    "why": "A two-step drop identifies a candidate, not a counterexample. It also gives an exact filter that applies to formal arrays, symbolic families, and realized graphs alike.",
    "compute": "1. Screen published feasible intersection arrays absent from the realized catalog for h²S_{h+2}>(h+2)²S_h. Test both endpoints exactly before pursuing realization. 2. For Q-polynomial graphs where θ₁ indexes the first nontrivial idempotent, use the Leonard recurrence u_{i−1}−βu_i+u_{i+1}=γ* to bound the same expression symbolically, including β=±2. 3. Search subcodes of the extended binary Golay code and its puncturings, starting at codimension two. For minimum weight 2t, reject a subcode unless its minimum supports form a t-design, as constant c_t requires. For survivors, verify distance-regularity by coset layers and certify any strict win against both endpoints."
  }
}
