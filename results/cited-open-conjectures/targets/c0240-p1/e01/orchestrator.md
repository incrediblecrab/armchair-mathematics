{
  "action": "swarm",
  "reason": "Search both for the smallest counterexample and for structured examples that a full enumeration would miss. The complement formulation gives an exact certificate for either route.",
  "hypothesis": {
    "idea": "Write C = G \\ B. Seek a family D of hole sets with |D| > 2^|C| such that every union of two members of D lies in a translate of C.",
    "why": "Taking complements gives exactly the required intersection property. All subsets of C attain equality, so the search has a known benchmark and needs only a witness beating it by one.",
    "compute": "For small n, enumerate C up to affine symmetry. Use subsets of translates of C as vertices, join distinct P,Q when P ∪ Q lies in a translate of C, and search for a clique of size 2^|C| + 1. In parallel, test larger structured families consisting of all hole sets of size at most r inside a window U: it suffices to cover every subset of U of size min(2r,|U|) by translates of C and check whether Σ_{j=0}^r binom(|U|,j) > 2^|C|. Also trace the quoted conjecture for published constructions, subjecting any candidate to the same exact union and cardinality checks."
  }
}
