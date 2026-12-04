{
  "action": "deepen",
  "reason": "At 8207, the 8191, 4099 and mod-2 constraints leave exactly 19 prefix–tail seeds, only nine nonzero seeds up to sign. This makes an unrestricted rigidity test practical at the only unresolved size through 8211. The evidence still favors the conjecture.",
  "hypothesis": {
    "idea": "Prove that the zero vector is the only ternary solution to B·a=H·a=0 at n=8207.",
    "why": "The 19 seeds have a simple description. Two have a₀ through a₁₆ constant ±1. The other 17 satisfy a₁₆₋ᵢ=−aᵢ: either the prefix is zero, or a₃,a₄,a₅,a₆ are independently ±1 and all other entries through index 8 are zero. In every case the 4099 links uniquely fix a₄₀₉₉ through a₄₁₀₃.",
    "compute": "Verify the seed list by enumerating the center and eight reflected pair sums against the two 8191 rows, then splitting surviving sums and enforcing Dᵢ=0 and both mod-2 rows. For nonzero seeds, join primes 4093 and 8179 first: since 8207=2·4093+21=8179+28, the first join needs only five new prefix and six new tail entries, and the second extends the prefix through 28. For the zero seed, partition by first nonzero index t=17,…,4098 and normalize aₜ=1. Continue descending-prime joins and check integer B·a and H·a on every survivor. Rigidity closes 8207; a nonzero survivor alone is not a counterexample. It must lift to an explicit nonconstant Boolean profile with four exact zero moments."
  }
}
