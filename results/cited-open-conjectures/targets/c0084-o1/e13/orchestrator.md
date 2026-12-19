{
  "action": "deepen",
  "reason": "No counterexample is known. In type (3,4,∞), the all-length corank-five exclusion makes corank six an exact test: a failure is equivalent to a zero-defect start below a positive corank-four point with no positive cover anywhere in the interval.",
  "hypothesis": {
    "idea": "Test whether a positive corank-four point can lie two ranks above a zero-defect start while every cover of that start has zero defect.",
    "why": "If every cover is regular, no positive corank-three point can lie above the start: a saturated chain to it would pass through a corank-five cover forced positive by the previous exclusion. Thus gap-three reflection edges cannot detect positivity, and gap-five edges end at regular corank-one points.",
    "compute": "Use the existing mask automata to form two languages keyed by the same canonical pair (w,x): A has regular corank-six x below some positive corank-four z; B has a positive corank-five cover of x. Test A minus B by reachability. Compare subwords by group element, not mask containment, and include covers outside [x,z]. If nonempty, extract a shortest witness with J empty and independently enumerate I_w, reporting q_w(z) and the degrees of x and every upward reflection neighbor. If empty, retain the transition-closure certificate."
  }
}
