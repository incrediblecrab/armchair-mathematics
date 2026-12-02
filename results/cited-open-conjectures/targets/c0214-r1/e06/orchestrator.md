{
  "action": "deepen",
  "reason": "Width 10 is the first unresolved width. An exact computation of log Z tests every coefficient sign on all 260,338 intervals with λ₁=10, including asymmetric shapes omitted by the complementary search.",
  "hypothesis": {
    "idea": "Test whether any connected width-10 interval has a negative linear coefficient, using a factored zeta transform to make the exhaustive search practical.",
    "why": "In a fixed row-major sweep of staircase cells, each inclusion α⊆β has exactly one path that adds the cells of β∖α in sweep order. One sweep therefore applies Z using only single-cell cover edges. Since [tʲ]Zᵗ=(log Z)ʲ/j!, a negative coefficient in any degree requires a negative linear entry on some subinterval.",
    "compute": "For each μ, start with v₀ concentrated at μ. To compute vₖ, copy vₖ₋₁, sweep cells x in row-major order adding each current entry at ν to ν∪{x} whenever that is a valid cover, then subtract vₖ₋₁. Retain disconnected intermediates. With D=lcm(1,…,55), accumulate the exact integer D[t]Ω=Σₖ(−1)ᵏ⁻¹(D/k)vₖ through k=55−|μ|. Reproduce the width-9 minimum 128/109395 as a control. For any negative entry, save λ, μ and the full chain vector, then verify its sign independently by descent counts. If none is negative, report the exact width-10 minimum and a shape attaining it."
  }
}
