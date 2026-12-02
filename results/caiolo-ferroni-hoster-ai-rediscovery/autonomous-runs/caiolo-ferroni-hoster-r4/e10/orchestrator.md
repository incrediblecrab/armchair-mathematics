{
  "action": "deepen",
  "reason": "The paving and tightened-leg searches varied hyperplanes with uniform restrictions. Merge hyperplanes that already contain short circuits instead. The change in the gamma polynomial is still additive, but different merges can now change its coefficients in different directions.",
  "hypothesis": {
    "idea": "Start at rank nine with P = ⊕_{i=1}^6 U_{2,m_i}. Choose proper flats F_i of P of rank at least 9 with rk_P(F_i ∩ F_j) ≤ 7 for i ≠ j. Take as bases the independent 9-sets of P not contained in any F_i. This gives an erection of the rank-eight truncation: each independent 8-set lies in exactly one prescribed hyperplane, either a chosen F_i or its original rank-eight closure. Test mixtures of F_i containing different numbers of whole lines and singleton points.",
    "why": "All flats through rank seven stay fixed. Each F_i replaces exactly the rank-eight flats contained in it, and no such flat is replaced twice. Thus the quartic is exactly G₀ + Σ_i Δ(F_i), even for an asymmetric packing. Unequal line sizes and different restriction types let the search vary the direction of the correction, not just its magnitude.",
    "compute": "Compute G₀ by flag inclusion–exclusion. For each merge type, recompute only flags using rank eight: replace the sum of lower-flag counts over the removed hyperplanes by the lower-flag counts inside F_i. Cache these corrections by restriction type. Search compatible packings, retaining actual labeled flats, and test each distinct quartic sum by an exact square-free Sturm count on (−∞,0). For any deficit, publish the line sizes and flats and independently rebuild H* by Möbius interval inversion."
  }
}
