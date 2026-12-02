{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. Test whether the two ways of inserting a maximum—preserving the LIS or raising it—each contribute nonnegatively after summing over all splits of a fixed degree. If both do, this proves the conjecture without requiring positivity for individual splits.",
  "hypothesis": {
    "idea": "Let B_s=(P_{s+1}−(s+1)P_s)/(x−1), set s=m−1, and write C=P_s B_n−B_s P_n. Test the coefficientwise bounds 0 ≤ C ≤ (n−s)P_s P_n.",
    "why": "For a permutation whose earliest prefix attaining its final LIS has length a, exactly s+1−a insertion slots raise the LIS. Thus B_s counts raising slots by the original LIS length, and (s+1)P_s−B_s counts preserving slots. The target difference is exactly ((n−s)P_sP_n−C)+xC.",
    "compute": "Test both bounds in every degree using the exact rows through 256, with P_0=B_0=1. If they survive, use RSK: a is the entry in the rightmost first-row cell of the recording tableau. Seek a counting comparison for marked slots conditional on the sum of the two first-row lengths. If a bound fails at degree d, compute the original differences at d and d+1 exactly; a failed auxiliary bound alone is not a counterexample."
  }
}
