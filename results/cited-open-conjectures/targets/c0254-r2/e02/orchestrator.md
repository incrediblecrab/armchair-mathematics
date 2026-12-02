{
  "action": "deepen",
  "reason": "The M/F lemma gives an exact filter: a three-bridge hub can fail only if at least one branch lacks both states. The previous base search missed a specific case even at small orders: if the port lies on a triangle, suppressing it produces a parallel edge, so the branch cannot arise by subdividing an edge of a simple cubic graph.",
  "hypothesis": {
    "idea": "Search for a branch whose only legal black-port state has load 1 and D = −1. Three copies would give a counterexample.",
    "why": "Load 1 forces each port to have the opposite color from the hub. With a black hub, each white-port branch then contributes D = +1, giving total D = +4. Color reversal gives −4 as the only other value.",
    "compute": "Enumerate connected simple graphs of odd order n with (3n−1)/2 edges and all degrees between 2 and 3; the unique degree-2 vertex is the port. Work by increasing order through at least n = 13, including triangle ports. With the port black, test M (D = 1) and F (D = −1, both port neighbors white). For each branch lacking both, compute its full table and test self-triples and mixed triples with the other tables. For any apparent failure, retain the assembled edge list and independently certify unsatisfiability at black counts N/2 and N/2+1 using the monochromatic-triple constraints."
  }
}
