{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. At 8213, an additional exact constraint cuts the 11 proposed prefixes to seven and links each one to the last lower-half entry. Rigidity here would exclude both 8213 and 8214.",
  "hypothesis": {
    "idea": "Test whether the only ternary solution of B·a=H·a=0 at n=8213 is zero, using 2053 before the folded 4099 join.",
    "why": "Since 8213=4·2053+1, Lucas reduction of B·a modulo 2053 gives a₀−a₁−4a₂₀₅₃+4a₂₀₅₄+6a₄₁₀₆=0 exactly: the left side has magnitude at most 16. Thus a₀ and a₁ have the same parity, leaving seven of the 11 mod-8209 prefixes. Reduction modulo 4 also gives a₄₁₀₆=0 if and only if a₀=a₁.",
    "compute": "For 0≤i≤7 set Dᵢ=aᵢ−a₁₅₋ᵢ−2a₄₀₉₉₊ᵢ. Enumerate D∈{−4,…,4}⁸ satisfying both folded rows modulo 4099 by matching two tables of 9⁴ entries. Join to the seven prefixes, enforcing the a₄₁₀₆ condition at D₇ and retaining the exact 2053 equation for later assignments. Apply both rows modulo 8191 through index 22, then exhaust first deviations by descending-prime joins. If a nonzero asymmetry survives exact B and H checks, complete its reflected pairs to a Boolean profile and report a counterexample only if its explicit nonconstant support gives four exact integer moment zeros."
  }
}
