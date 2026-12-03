{
  "action": "deepen",
  "reason": "The Tits line stabilizer attains equality, but its nonparabolic maximal stabilizers remain untested. This is a finite search that can settle every action of that group, not just another example.",
  "hypothesis": {
    "idea": "A nonparabolic maximal subgroup H of G = ²F₄(2)′ meets enough conjugacy classes to give δ(G/H) < 89/325.",
    "why": "The line action has exactly 4,921,344 derangements. A counterexample must have fewer; no estimate or near miss is needed.",
    "compute": "For each maximal H, use table-of-marks data if available: sum [G:N_G(C)]φ(|C|) over conjugacy-class representatives of cyclic subgroups C with zero fixed cosets on G/H. This counts each derangement once via the subgroup it generates. Otherwise use the coset permutation character and sum the sizes of its zero classes. Recover 4,921,344 for the line stabilizer as a control, then report each H and its exact count D. For any strict violation, identify the embedding and list the summands."
  }
}
