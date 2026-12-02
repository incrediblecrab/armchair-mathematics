{
  "action": "deepen",
  "reason": "The Vámos tests varied class sizes around one exceptional pair. Two overlapping Vámos configurations let a flag encounter rank constraints from both, a case not covered by the common-separator certificates.",
  "hypothesis": {
    "idea": "Use five clone classes with supports A={1,2,3,4} and B={2,3,4,5}. On each support D choose an exceptional pair and define v_D(S) from S∩D: 0 on the empty set, 2 on singletons, 3 on ordinary pairs, and 4 on the exceptional pair and all larger sets. Set c(S)=min(r,a v_A(S)+b v_B(S)). This is an integral polymatroid rank function: each summand is a Vámos rank function on unions of clone pairs, and truncation preserves submodularity.",
    "why": "The three shared classes allow the two exceptional pairs to coincide, intersect, or be disjoint. Comparing those placements at fixed weights and class sizes changes the flat incidences without changing the singleton ranks.",
    "compute": "Start with (a,b)=(1,2),(1,3),(2,2), ranks 9≤r≤min(15,4a+4b), and inequivalent exceptional-pair placements. Give class i size m_i≥c({i}), varying the five excesses asymmetrically. For occupancy f the natural matroid has rank R(f)=min_{S⊆[5]}(c(S)+Σ_{i∉S}f_i). Enumerate flat types by requiring R(f+e_i)>R(f) whenever f_i<m_i; only f_i=m_i or f_i<c({i}) need be tried. Use the logged top-column recurrence with superflat multiplicity ∏_i binom(m_i−f_i,g_i−f_i). Report a counterexample only with the full parameters, exact polynomial, and a Sturm count showing fewer real roots than the square-free degree."
  }
}
