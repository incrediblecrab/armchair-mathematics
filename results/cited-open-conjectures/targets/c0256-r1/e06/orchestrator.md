{
  "action": "team",
  "reason": "The even part is itself nearly extremal, a constraint not used in the proposed 22-step search. At o=321 alone, applying the previous modulus bounds to that part raises the requirement from 22 to 36 odd unsigned steps.",
  "hypothesis": {
    "idea": "A size-641 counterexample in Z_1024 may be impossible because no odd mask supports the steps forced by a near-extremal even part.",
    "why": "At o=321, E has size 320. Write u for its odd count and v=320−u for its even count. The existing v≥141 gives u≤179. Applied inside E, the doubling count forces at least 192−u>0 signed steps on its odd mask in Z_256. If u≥166, the overlap bound strengthens this to at least 2u/3−64>46, contradicting the certified limit of 23 unsigned steps at weight ≥161. Thus v≥155. Back in Z_512 this forces at least 320+2·155−512=118 signed steps, hence at least 59 unsigned, of which at least 36 are odd.",
    "compute": "Run three tests in parallel: (1) propagate the exact rounded parity and overlap inequalities recursively for each o=321,…,328, retaining all feasible splits; (2) at weight 321 in Z_512, use exact binary feasibility to find incompatible odd-step tuples and their unit dilates, first targeting 36 simultaneous steps; (3) search directly for a witness using the stronger condition that every forced signed k is active on both J and E and has k,2k∈E. Accept a candidate only after an exact ordered-triple cube count, including repetitions, returns zero."
  }
}
