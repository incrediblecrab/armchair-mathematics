{
  "action": "deepen",
  "reason": "Order 23 is the first open order for k=6, with only three degree branches. The induced-path test can reject a core before enumerating individual attachments, and the confined-game results for previously tested masks remain valid when the degree budget changes.",
  "hypothesis": {
    "idea": "No order-23 core admits enough mutually compatible attachments to defeat three cops. Test this exhaustively for (maximum degree, core order) = (6,16), (7,15), and (8,14).",
    "why": "Let X be the neighbors in the core H of an attachment x to the guard vertex v. Start with U={i : deg_H(i)<d}, which contains every legal X. If i-j-k-l is an induced path in H and j,k,l are outside U, delete i from U: putting i in X would force the induced path v-x-i-j-k-l. Repeating this deletion preserves every legal X. An empty U rejects the core outright.",
    "compute": "Enumerate all required cores, including folded 16-vertex cores; reuse known cores and confined-game outcomes. From each surviving U enumerate nonempty masks of size at most d-1, then apply exact path and confined-game tests. Pack d surviving masks, allowing repetitions, subject to vertex capacities. For each pair test both choices of the edge between attachments; count forced edges against both degree budgets. Exhaust the remaining completions. Report a counterexample only with its graph6 string, an exact induced-P6 exclusion, and a three-cop evasion fixed point covering every opening multiset; otherwise report which branches were exhausted."
  }
}
