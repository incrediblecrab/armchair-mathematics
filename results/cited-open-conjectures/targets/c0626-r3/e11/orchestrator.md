{
  "action": "deepen",
  "reason": "The last C₉⁵ kernel test excluded one table, not the ten-full-cell family. Tables sharing the same ten full cells differ by only five terms, so one margin computation can screen all their extensions.",
  "hypothesis": {
    "idea": "Some 4×6 table with ten cells of multiplicity 8 and five further terms admits additive labels in C₉⁵ for which no 45 terms sum to zero.",
    "why": "Here D=41 and k₀=5, so a miss at length 85 suffices. Record three row and five column margins modulo 9. A labelling avoiding 45 exists exactly when the feasible 45-term margins miss a free rank-three direct summand K of (ℤ/9)⁸: quotienting by K gives the labels, and every map to C₉⁵ kills such a summand.",
    "compute": "Enumerate ten-cell cores B up to row and column permutations. Cache their feasible margin sets M_B(j) for j=40,…,45. For each five-term extension E, its target set is exactly the union of m(U)+M_B(45−|U|) over submultisets U of E. First screen the core alone: discard its entire branch if every ternary three-space V has 3V meeting M_B(45). For surviving extensions test lifts of V in adapted coordinates as graphs (a,3F(a mod 3)); each feasible margin (a,3b) forbids F(a mod 3)=b. Prioritize cores with the most surviving spaces. For any surviving K, output the table and explicit quotient labels, then independently compute the indexed count F(45,0); only zero certifies a counterexample."
  }
}
