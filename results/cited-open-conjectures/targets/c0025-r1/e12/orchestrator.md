{
  "action": "team",
  "reason": "Three unclosed actions have point stabilizers given by automorphism centralizers. Power maps in the automorphism extension can decide exactly which prime-to-p classes meet such a stabilizer, without a subgroup class fusion.",
  "hypothesis": {
    "idea": "Test ²E₆(2)/F₄(2), E₆(2)/F₄(2), and ³D₄(2)/G₂(2) in parallel, using the defining outer automorphism α of order p = 2, 2, and 3, respectively.",
    "why": "For H = C_G(α) and h of order coprime to p, the G-class of h meets H iff some y in G⟨α⟩ has p-part conjugate to α and prime-to-p part conjugate to h. The forward witness is y = αh after conjugating h into H. The converse works even if the extension fuses G-classes, since α normalizes H. If the prime-to-p part of g misses H, then g also misses H.",
    "compute": "Identify the outer class by verifying C_G(α) = H. Use extension-table power maps to mark the witnessed prime-to-p classes, then sum the sizes of all classes inside G whose prime-to-p parts are unmarked and divide by |G|. Report the exact lower bound and compare it with 89/325. If it falls short, resolve the remaining mixed and p-element classes by subgroup fusion or fixed-coset counts; only an exact derangement proportion below the threshold is a counterexample."
  }
}
