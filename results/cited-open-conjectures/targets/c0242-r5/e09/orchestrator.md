{
  "action": "deepen",
  "reason": "At 8211, two primes reduce the unrestricted rigidity search to 7,065 seeds before the mod-8191 test. Proving rigidity would exclude 8212 by successor transfer; a surviving asymmetry would be a candidate, not a counterexample.",
  "hypothesis": {
    "idea": "For n=8211, the folded equations B·a=H·a=0 have no nonzero ternary solution.",
    "why": "Mod 8209 gives a₁=0 and a₂=−a₀. Since 8211=2·4099+13, set Dᵢ=aᵢ−a₁₃₋ᵢ−2a₄₀₉₉₊ᵢ for 0≤i≤6. The folded mod-4099 rows are Uᵢ=(−1)ⁱC(13,i) and Vᵢ=(−1)ⁱC(11,i−1), with V₀=0. Both vanish integrally against D: |V·D|≤4096 and |(U−4V)·D|≤1320. Reduction modulo 13 and 11 gives D₀=D₁=0. Elimination gives 8D₂=11(5D₄−15D₅+24D₆), so |D₂|≤4 forces D₂=0, then 5 divides D₆ and hence D₆=0. Back-substitution leaves exactly D=(0,0,0,3y,3y,y,0), y∈{−1,0,1}.",
    "compute": "Enumerate a₀,…,a₁₃ and a₄₀₉₉,…,a₄₁₀₅ under these links. Checkpoint: 5,625 seeds for y=0 and 720 for each sign. Extend each through a₂₀ and filter by both rows mod 8191 and mod 2. Exhaust survivors by descending-prime joins and exact integer tail checks, retaining the zero seed for first-nonzero branching. If a nonzero vector survives, test compatible Boolean profiles at 8212; report a counterexample only with explicit nonconstant support and four exact zero moments."
  }
}
