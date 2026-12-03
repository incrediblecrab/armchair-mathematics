{
  "action": "team",
  "reason": "Run three independent attacks: prove a quadratic bound by counting boundary edges around disjoint minimal blocks; derive a lower bound on sensitivity by random restrictions that preserve many sensitive endpoints; and search for recursive gadgets whose block sensitivity grows faster than squared sensitivity under composition.",
  "direction": null,
  "hypothesis": {
    "idea": "Use a common normal form: the base input is zero, the coordinates are partitioned into m blocks, and flipping any one whole block changes the output while flipping a proper subset of that block does not.",
    "why": "Take a maximizing witness, shrink each block to an inclusion-minimal sensitive subset, fix unused coordinates, and translate the base input to zero. This preserves all m witnesses without increasing sensitivity. Each block has size at most s because deleting any bit at its endpoint changes the output. The remaining target is exactly m ≤ C s².",
    "compute": "For fixed m, block sizes, and sensitivity cap d, encode the normal form as a Boolean labeling problem with at most d disagreeing neighbors per vertex. Use infeasible cases to identify counting lemmas and feasible cases as candidate gadgets. For a negative result, require a certified unbounded family, not just a large finite ratio."
  }
}
