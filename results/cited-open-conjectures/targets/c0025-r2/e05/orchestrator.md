{
  "action": "deepen",
  "reason": "The Tits equality case supports sharpness, but the searches have not exhausted even the tabulated actions. A table of marks gives exact derangement counts for every maximal stabilizer at once, without resolving ordinary class fusions.",
  "hypothesis": {
    "idea": "Test whether an unexamined maximal stabilizer in a simple group with an available table of marks yields a strict counterexample.",
    "why": "Write m(H,C) for the number of cosets in G/H fixed by C. Every generator of a cyclic subgroup C is a derangement exactly when m(H,C)=0. Counting generators partitions the elements of G without overlap, and the diagonal mark gives |N_G(C)|=|C|m(C,C).",
    "compute": "Sweep complete tables of marks for nonabelian simple groups. For each maximal proper H, sum D = Σ φ(|C|)|G|/(|C|m(C,C)) over conjugacy-class representatives of cyclic subgroups C with m(H,C)=0. Check that the unrestricted sum is |G|, then compare 325D with 89|G| using integers. For any strict failure, report the group, stabilizer class, and contributing cyclic classes with their exact counts. Otherwise report the minimum and which groups the sweep actually covered."
  }
}
