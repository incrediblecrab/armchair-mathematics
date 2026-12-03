{
  "action": "deepen",
  "reason": "The evidence favors the inequality; no counterexample is known from these rounds. The next proof step to audit is whether cut compression always gives a smaller graph to which minimality applies. Preserving radius is not enough if the result is an even path.",
  "hypothesis": {
    "idea": "Every smallest cyclic counterexample consists of one cyclic block with at most one pendant path at each block vertex.",
    "why": "Two cyclic blocks can be separated at a cut vertex while retaining a cycle. At a cut vertex with at least three components, retain a deepest component if it is not a path rooted at the cut, and compress the union of the others. If the deepest component is a rooted path, compress a single cyclic side instead: two other components remain, so the cut vertex still has degree at least three. In both cases the result cannot be an even path.",
    "compute": "Audit these choices on the block-cut tree, measuring each component's height after adjoining the cut vertex x. For each compression, prove strict decrease of (n,m) and nonincrease of R using the rooted-cap bound with the actual retained neighbor weights. Verify radius exactly: if the compressed side has height h no greater than the retained height H, every retained vertex y has unchanged eccentricity max(ecc_retained(y), dist(y,x)+h), and no vertex on the compressed side beats x. Check explicitly that the case split covers cycles sharing x, branching outside the block, and multiple arms at one root."
  }
}
