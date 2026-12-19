{
  "action": "deepen",
  "reason": "In C₃⁷, two copies of each ±eᵢ give 28 terms with no odd-length zero sum. Appending any single term fails: two terms from each axis can cancel any prescribed vector, giving a 15-term zero sum. This makes 29 terms a sharp place to test a change of support rather than another insertion.",
  "hypothesis": {
    "idea": "Look for a 29-term sequence consisting of 27 terms in small direct summands of C₃⁷ and two unrestricted terms crossing the summands. Start with ranks 2+2+2+1, then 3+2+2. Allow the local supports and lengths to vary, not just the two crossing terms.",
    "why": "D(C₃⁷)=15 and k₀=5, so a sequence missing length 15 is already a counterexample. Two crossing terms couple the local choices, but their four indexed subsets still permit an exact search by combining small tables.",
    "compute": "For each local sequence Bᵢ and projected crossing terms uᵢ,vᵢ, tabulate Aᵢ(a,b), the attainable subsequence lengths with sum −a uᵢ−b vᵢ, for a,b∈{0,1}. Merge identical four-bitset profiles at each local length. Combine profiles with total local length 27: a hit requires 15−a−b to be absent from the sumset of the Aᵢ(a,b) for all four pairs. Retain a representative for each profile so any hit yields an explicit sequence; independently verify its indexed count N₁₅=0 by group-algebra DP."
  }
}
