{
  "action": "deepen",
  "reason": "The (9,4) witness is one vertex short of the target 28. Each insertion gap gives an exact 2-SAT problem, and a contradiction identifies which old edges could matter to a repair.",
  "hypothesis": {
    "idea": "The reported K_27 coloring extends to an avoiding K_28 after changing few, possibly zero, old edges.",
    "why": "Fix a gap for the new vertex x. A forbidden copy containing x uses at most two edges incident to x, so any copy whose old edges already match yields a unit or binary clause. If the clauses are inconsistent, retain one supporting copy per clause on implication paths p→¬p and ¬p→p. Any successful repair in that gap must change at least one old edge used by those copies; otherwise the contradiction survives.",
    "compute": "Test all 28 gaps at edit distance zero first. Then search by increasing old-edge edit budget, branching only on old edges supporting a contradiction, or on edges of an old-only forbidden copy if an edit creates one. For any solution, output the 28 red row masks and independently verify zero red paths in each orientation on all 6,906,900 nine-subsets and zero blue perimeters on all 20,475 quadruples. If none is found, report only the edit radius exhausted across all gaps."
  }
}
