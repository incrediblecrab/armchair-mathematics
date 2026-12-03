{
  "action": "team",
  "reason": "The evidence favors Liu–Xu. Two reduced scans can now decide whether any genus-24 tuple exceeds the prediction at 5 or 7. A third test targets the more sensitive genus-50 case, where the KdV prefactor is divisible by 5³ and the previous family already attained exponent 25.",
  "hypothesis": {
    "idea": "Test for excess at (24,5), (24,7), and among the 26-mark genus-50 tuples with exactly 23 copies of τ₂.",
    "why": "The certified lower-genus bounds force a shortest genus-24 excess to have length 3 mod 5 or 2 mod 7, respectively. At (50,5), replacing one more τ₂ by a variable exponent preserves the prefactor 125 while testing tuples outside the previous family.",
    "compute": "At genus 24 scan partitions of 69: at 5 retain parts ≥1 and lengths 3 mod 5; at 7 retain parts ≥2 and lengths 2 mod 7. Separately test ⟨τ₂¹²τ₅₈⟩₂₄ and ⟨τ₃⁸τ₅₄⟩₂₄ for attainment. At genus 50 scan ⟨τ₂²³τₐτ_bτ_c⟩₅₀ for 3≤a≤b≤c and a+b+c=127. For each scan use labelled normalized DVV: with N=CI and k=νₚ(C)−q>0, a nonzero N mod pᵏ certifies excess. Report the individual tuple and residue for any hit."
  }
}
