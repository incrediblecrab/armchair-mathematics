{
  "action": "deepen",
  "reason": "At 8215, a Lucas constraint modulo 37 eliminates all six nonzero prefixes before the mod-4099 search. It applies to every Boolean profile of degree at most 8212, so it also covers both restrictions needed to settle 8216.",
  "hypothesis": {
    "idea": "Every Boolean profile on 0,…,8215 of degree at most 8212 is palindromic. Test this weaker claim rather than rigidity for unrestricted ternary vectors.",
    "why": "Write h=37²=1369. Since 8214=6h, the vanishing 8214th differences at shifts t=0,1 reduce modulo 37 to Σ_j (−1)^j C(6,j)F(t+jh)=0. The absolute bound is 32<37, so both sums vanish exactly. The subset sums of the positive weights (1,15,15,1) and negative weights (6,20,6) intersect only at 0 and 32. Thus each seven-entry progression is monochromatic. Its endpoints give a₁=−a₀, which among the seven reported prefixes permits only a₀=⋯=a₆=0. Now a₀=0 equates the two progression colors, forcing zeros also at 1369,1370,2738,2739 and 4107.",
    "compute": "Join the zero prefix and these forced zeros to the folded mod-4099 rows, retaining the mod-2053 consequences a₄₁₀₆=0, a₂₀₅₃=a₂₀₅₆ and a₂₀₅₄=a₂₀₅₅. Extend modulo 8191 and subsequent primes by normalized first nonzero index. Exhaustion would settle 8215–8216 by reflection transfer; a survivor counts as a counterexample only after Boolean reconstruction and four exact integer moment zeros."
  }
}
