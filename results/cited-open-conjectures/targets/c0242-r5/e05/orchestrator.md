{
  "action": "deepen",
  "reason": "At 8201, two additional primes reduce the 245 surviving row-10 prefixes to just the zero prefix. This gives a stronger starting point for an unrestricted reflection-rigidity test that could settle both 8201 and 8202.",
  "hypothesis": {
    "idea": "At n=8201 the only ternary asymmetry vector a satisfying both even centered moment equations is zero.",
    "why": "For n=rp+s, write w_j=(−1)^j C(r,j), 0≤j≤⌊r/2⌋. At 8201=9·911+2, Lucas separates the two squared residues: Σw_j(a_{911j}+a_{911j+2}) and Σw_j a_{911j+1} vanish mod 911. Their magnitudes are at most 512 and 256, so both vanish exactly. Reduction mod 3 gives a₀+a₂=0 and a₁=0. At 8201=7·1171+4, put X_j=a_{1171j}+a_{1171j+4}, Y_j=a_{1171j+1}+a_{1171j+3}, Z_j=a_{1171j+2}. The two moments give Σw_j(X_j−Y_j)=Σw_j(Y_j−2Z_j)=0 mod 1171. Each magnitude is at most 256, so reduction of the exact zeros mod 7 gives X₀=Y₀=2Z₀. Hence a₄=3a₂, forcing a₂=0 and then a₀ through a₄ all zero. The row-10 filter now forces a₅ through a₁₀ zero too.",
    "compute": "Use the mod-4099 relations to fix a₄₀₉₉=a₄₁₀₀=0. For each first nonzero index t=11,…,4098 normalize a_t=1 and run descending-prime prefix joins on both even moments. Record a reproducible exclusion for each t. If a vector survives, check both moments exactly, then solve the two odd moments over the remaining equal reflected pairs. Count a hit only with an explicit nonconstant Boolean support and four exact integer zeros. If every t is excluded, apply the reflection and overlapping-restriction argument to 8201–8202."
  }
}
