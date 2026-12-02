{
  "action": "deepen",
  "reason": "A smallest branch lacking both M and F must have its port in a cyclic block: a port with two bridge children is covered by the tree lemma. Every branch hanging off that block is smaller, so it has M or F. This lets two explicit gadgets replace the entire library of hanging branches without losing a potential obstruction.",
  "hypothesis": {
    "idea": "Every cyclic root block retains M or F when each non-root degree-2 vertex is decorated with either A (subdivided K3,3) or B (a new port with two A children).",
    "why": "A contributes only the load-1 M state, which any M branch can simulate across an opposite-color attachment regardless of its actual load. B contributes only the load-0 F state. Thus every coloring of the replacement lifts with the same imbalance and root load. Conversely, A and B are actual graphs, so a failed decorated block gives a genuine missing-state branch.",
    "compute": "First test every rooted cycle through length 18 with all A/B decorations. Then test subdivisions of bridgeless cubic multigraph kernels through order 6, including parallel-edge kernels, with up to eight decorated vertices plus the root; retain only simple blocks. Compute exact port tables by dynamic programming, adding the signed gadget imbalances and enforcing the load bound at each block vertex. If a table lacks M and F, test it in hub triples and bridge joins. Report a counterexample only after expanding the gadgets and certifying exclusion of both D=0 and D=2."
  }
}
