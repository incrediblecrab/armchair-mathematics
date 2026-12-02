{
  "action": "deepen",
  "reason": "The larger sporadic actions were sampled, not exhausted. Their published orbital eigenmatrices allow an exact search without constructing the vertex sets, and a winning union on a named coset action would already have a realization.",
  "hypothesis": {
    "idea": "An untested union of orbitals in a multiplicity-free sporadic coset action may be distance-regular with an interior maximizer, even if no single orbital gives that graph.",
    "why": "Diameter gives a rigorous pruning rule: once a union reaches every orbital in at most four steps, every larger union has diameter at most four and cannot refute the conjecture. This can make exhaustive union testing practical where individual large actions were only sampled.",
    "compute": "Take the previously unexhausted actions of rank at least six with exact orbital multiplication tables or eigenmatrices. Enumerate unions of nonidentity orbitals in transpose-closed blocks. Prune a branch when (I+A)^4 has full orbital support; do not prune merely because A is disconnected. For each connected survivor, recover distance shells from successive supports and test constancy of the three neighbor counts across each shell. For every distance-regular survivor, isolate θ₁ exactly and test whether the same interior i has both D(i,d−1)>0 and D(i,d)>0. Certify a hit by the group, stabilizer, selected orbitals, intersection array, and both exact signs; otherwise identify which actions were exhausted."
  }
}
