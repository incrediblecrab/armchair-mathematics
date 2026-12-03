{
  "action": "deepen",
  "reason": "At (4,7), the certified upper bound is 21, exactly the conjectured value. One unrestricted decision at N=20 therefore settles the pair: SAT proves equality; UNSAT refutes the conjecture.",
  "hypothesis": {
    "idea": "The explicit 24-vertex colouring may contain a 20-vertex restriction avoiding both red MC₄ and blue AP₇.",
    "why": "Red MC₄ avoidance survives deletion, so the four deleted vertices need only meet every blue AP₇. There are just 10,626 deletion sets to test.",
    "compute": "Decode the row masks, enumerate the blue AP₇ vertex sets, and test every four-vertex deletion for a hit on all of them. If none works, run unrestricted SAT on 20 vertices with 190 edge variables, 4,845 cycle clauses and 77,520 path clauses; use a best deletion only as a solver hint, never as a constraint. For SAT, publish the row masks and independently verify both forbidden-copy counts are zero. For UNSAT, retain the exact CNF and an independently checked refutation certifying R_ord(MC₄,AP₇) ≤ 20 < 21."
  }
}
