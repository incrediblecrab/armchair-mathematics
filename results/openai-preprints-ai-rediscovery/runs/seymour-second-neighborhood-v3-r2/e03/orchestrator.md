{
  "action": "deepen",
  "reason": "Certify the minimum-outdegree-five exclusion. The reported UNSAT results suggest the finite search is tractable; the missing steps are a Lean proof that every counterexample yields an instance and kernel-checked coverage of all instances. Together with `exists_good_of_outdegree_le_four`, this would prove that every counterexample has minimum outdegree at least six, without claiming P.",
  "direction": "bound",
  "hypothesis": {
    "idea": "At a minimum-degree-five root v, let A be its five first neighbors and B its at most four second neighbors. Keep all arcs inside A ∪ B. For each b ∈ B, replace its exterior successors by a prefix of one common five-element set, of length max(0, 5 − |N(b) ∩ (A ∪ B)|).",
    "why": "Every child a ∈ A has all its successors in A ∪ B, so its first neighborhood and its internal two-step targets are unchanged. Its new exterior second-neighbor count is the maximum prefix length among its B-successors, no larger than their original exterior union. Thus every bad child stays bad, while every b retains outdegree at least five.",
    "compute": "Encode |B| = 0 through 4 separately, requiring degree at least five on A ∪ B but badness only on A. Split on the orientation of A. If using the 152 reported representatives, check coverage by explicit permutations for every labeled sinkless orientation. Replay UNSAT traces against the exact Boolean encoding justified by the compression lemma; do not rely on solver status or `native_decide`."
  }
}
