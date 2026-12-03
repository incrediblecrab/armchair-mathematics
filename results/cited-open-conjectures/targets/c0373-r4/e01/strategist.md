[
  {
    "idea": "A low-order failure occurs on a shoulder of the LIS distribution: test orders 2 through 6 for 64 ≤ n ≤ 256 and |k−2√n| ≤ 4n^(1/6).",
    "why": "On the Tracy–Widom scale, the discrete operator L has continuous analogue T(f) = (f′)²−ff″. Even if a density is log-concave, T(f) need not be log-concave. This suggests testing both shoulders, not just the mode.",
    "compute": "Generate all required counts in one exact series calculation. Put F₀=1, F₁=Σ z^m/(m!)². The Toda identity for Gessel’s determinants gives Fⱼ₊₁=[Fⱼ(Fⱼ′+zFⱼ″)−z(Fⱼ′)²]/Fⱼ₋₁. Start F₁ through degree 304; losing one degree per step still gives F₄₈ through degree 256. Extract Pₙ,ⱼ=(n!)²[zⁿ](Fⱼ−Fⱼ₋₁). For order r, apply L to the exact window k−r through k+r, discarding one entry at each end per step.",
    "progress_signal": "A certificate is (n,k,r), the 2r+1 starting counts, and their negative final integer. A negative value from the continuous analogue alone does not count."
  },
  {
    "idea": "A delayed failure occurs far to the right of the mode, near k=(2−√2)n, where the row may remain nearly flat in log scale for several iterations.",
    "why": "The expected number of increasing k-subsequences, binom(n,k)/k!, is a surrogate, not the LIS probability. Its discrete log-curvature is approximately 2/k+1/(n−k), minimized at (2−√2)n. There L subtracts nearly equal products; a site slightly flatter than its neighbors can become a dip in a later iterate.",
    "compute": "Generate complete exact rows for n=64,96,128,160,192 by the same series recurrence, starting at degree 2n. Iterate each row up to order 12 with zeros only outside [1,n]. Track the smallest ratio aₖ²/(aₖ₋₁aₖ₊₁) in 0.50n ≤ k ≤ 0.68n by integer cross-multiplication, while checking signs on the whole row.",
    "progress_signal": "Save the exact starting window and negative entry for any failure. Conversely, stop if a nonnegative iterate satisfies aᵢ² ≥ 3aᵢ₋₁aᵢ₊₁ everywhere: L preserves this inequality, so that n is certified at every order, not merely through order 12."
  },
  {
    "idea": "A finite-n sign change occurs near the right endpoint at fixed defect d=n−k. Test 1 ≤ d ≤ 12 and orders 2 through 4 over an unbounded range of n.",
    "why": "Unlike a moving shoulder, this window is exactly polynomial in n. Its large-n leading term can hide a negative interval at intermediate integers, but polynomial sign analysis can find or exclude every such interval.",
    "compute": "For n ≥ 2j, RSK gives Bⱼ(n)=Pₙ,ₙ₋ⱼ as the sum of squared tableau dimensions over shapes (n−j,μ), μ a partition of j. The hook formula makes each dimension polynomial of degree j, so interpolate Bⱼ exactly from 2j+1 hook-formula evaluations. Use B₀=1 and Bⱼ=0 for j<0. Form Q(n)=(LʳB)𝒹 symbolically; its entire input window is valid for n ≥ A=2(d+r).",
    "progress_signal": "If all forward differences of Q at A, including Q(A), are nonnegative, the Newton expansion excludes this whole integer ray. Otherwise isolate the real roots and test one integer in each nonempty integer portion of an open sign interval above A, plus A itself. An explicit n with Q(n)<0 certifies (n,k=n−d,r)."
  }
]
