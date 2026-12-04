{
  "action": "deepen",
  "direction": "notP",
  "reason": "Search graphs with nonabelian symmetry and unequal orbit sizes. This changes how two-step paths overlap while retaining an exact test with only one weight variable per orbit.",
  "hypothesis": {
    "idea": "Use vertex sets that are disjoint unions of three or four coset spaces G/H. Start with A₄ acting on A₄, A₄/C₂ and A₄/C₃, of sizes 12, 6 and 4. Search all G-invariant oriented relations on this 22-vertex set before adding a fourth orbit.",
    "why": "For a representative vᵢ of orbit i, set Qᵢⱼ = |N₁⁺(vᵢ) ∩ Oⱼ| − |N₂⁺(vᵢ) ∩ Oⱼ|. Averaging any strict weight vector over G preserves every strict inequality, so strict weights exist exactly when Qx > 0 has a solution x > 0. Unequal orbits allow a cross relation to have different forward and reverse degrees, a feature absent from the equal cyclic layers.",
    "compute": "Enumerate G-orbits on ordered vertex pairs. For each orbit paired with a distinct reverse, choose forward, reverse or neither; omit self-reverse orbits. Compute exact second sets by bitset union, then test Qx ≥ 1, x ≥ 1 over the rationals. On a hit, clear denominators and certify the representative counts and lifted gaps in Lean with `notP_of_weighted_gap`. On exhaustion, record the exact census and repeat with a second copy of A₄/C₂."
  }
}
