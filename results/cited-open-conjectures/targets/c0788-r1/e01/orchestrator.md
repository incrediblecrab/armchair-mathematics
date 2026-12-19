{
  "action": "swarm",
  "reason": "Two parallel lines already give zero-sum-free examples one point below each claimed threshold: take both full lines at x=0,1 for even n, or delete one point from each for odd n. The question is whether a different arrangement can gain one point.",
  "hypothesis": {
    "idea": "Search independently for perturbations of the two-line examples, constructions lifted from small quotients at composite n, and unstructured small-n witnesses.",
    "why": "The quotient search can detect obstructions that exist only at composite n, while the unstructured search avoids assuming a counterexample must resemble the known lower bound.",
    "compute": "Target exactly 2n-1 distinct points for odd n or 2n+1 for even n. For each candidate S, compute the coefficient of t^n X^0 Y^0 in the product of (1+t X^a Y^b) over (a,b) in S, reducing exponents of X and Y modulo n and retaining integer coefficients. This counts the forbidden subsets exactly; report the coordinates and coefficient if it is zero."
  }
}
