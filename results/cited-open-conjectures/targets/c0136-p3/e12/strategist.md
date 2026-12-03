[
  {
    "idea": "Test I = ⟨τ₇⁵τ₈⁶τ₉⁶⟩₄₁ for a 7-adic excess. The conjectured exponent is 13; Holmes allows 14.",
    "why": "Two dilaton insertions multiply this 17-mark integral by 97·98, with 7² dividing 98. Unlike a profile with seven identical marks, its labelling factor 5!6!6! is a 7-adic unit. This gives a one-digit test on a complete coefficient, not on an individual recursion term.",
    "compute": "Use the Witten–Kontsevich free energy F with genus weight ε^(2g). Compute K = [ε⁸² t₇⁵t₈⁶t₉⁶] ∂²F/∂t₁² at all other times zero. Solve the three-time string equation u = x + Σ tⱼRⱼ[u] for j = 7,8,9, retaining x through differentiation. The required density is u³/3 + ε²(uₓ²/24 + u·uₓₓ/6) + ε⁴uₓₓₓₓ/144. Truncate the three time degrees at (5,6,6); homogeneity fixes the x-degree at each genus and time monomial.",
    "progress_signal": "Exactly I = (5!6!6!)/(97·98) · K. Thus 7¹²K is 7-integral by Holmes, and a nonzero residue modulo 7 certifies ν₇(I) = −14. A zero excludes this tuple."
  },
  {
    "idea": "At (24,5), search for a nonzero sum of all separating contributions with every join coefficient divisible by 5. Start with ⟨τ₂⁴τ₆³τ₇⁴τ₁₁τ₁₇⟩₂₄.",
    "why": "Pivot on one τ₂. For every remaining exponent d ≡ 1 or 2 mod 5, the DVV join multiplier (2d+1)(2d+3) vanishes mod 5. After scaling by 5¹², the genus-23 term and all odd-genus splits vanish by the established bounds. The entire even-genus split sum is therefore an obstruction that an isolated low-valuation summand is not.",
    "compute": "Test ⟨τ₂τ_R⟩₂₄ with |R| = 12 or 17, entries in {2,6,7,11,12,16,17}, and Σ(d−1) = 68. For each even h from 2 to 22, enumerate labelled subsets S of weight Σ(d−1) = 3h−2. Use string and the lower-genus data to sum (5^(h/2)⟨τ₀τ_S⟩ₕ)(5^((24−h)/2)⟨τ₀τ_{R−S}⟩₂₄₋ₕ) modulo 5, retaining binomial multiplicities and the DVV factor 1/2.",
    "progress_signal": "A nonzero sum forces excess in the pivot tuple or one of its explicitly listed joins: otherwise both 5¹²·15I and every scaled join vanish mod 5. Compute those few complete integrals and report the first with valuation below −12. A zero sum alone excludes nothing."
  },
  {
    "idea": "Test for a genuine deficit at (18,13), the first genus where the conjecture requires 13³.",
    "why": "Holmes gives exactly 3 as the ceiling, but the genus-19 witness does not give a genus-18 lower bound. Nor can the smooth-automorphism theorem force 13³ here: the Hurwitz bound through genus 18 is 84·17 < 13³. The full deficit test is small enough that no inference from a short-mark sample is needed.",
    "compute": "Enumerate all 239,943 partitions of 51, mapping each part b to a = b+1. For each labelled integral I use normalized DVV with C = 24¹⁸·18!·∏(2a+1)!! and N = CI. If v = ν₁₃(C) ≤ 2, integrality of N suffices; otherwise test N modulo 13^(v−2). Try ⟨τ₆³τ₃₇⟩₁₈ first for a cheap rejection, but retain parts 1 in the exhaustive pass.",
    "progress_signal": "One nonzero residue proves attainment and closes this pair in favor of Liu–Xu. If every required residue vanishes, the complete table certifies ν₁₃(D₁₈) ≤ 2, a counterexample. Until such a certificate exists, the logged evidence favors the conjecture."
  }
]
