{
  "action": "deepen",
  "reason": "At c=5, k=4, one certificate on 20 vertices could close all 69 remaining sizes r=11–79. Test the Hall obstructions first: their minimum charge is computable exactly without enumerating orientations.",
  "hypothesis": {
    "idea": "There is a nonnegative convex charge w(|d⁺−8|) such that every non-Hamiltonian four-per-class selection costs at least 1, but 20 E[w(|B−8|)] < 1 for B distributed as Bin(16,1/2).",
    "why": "The reported convex averaging bound would then force a selection of cost below 1 in every regular ambient orientation. That selection must contain a 4-balanced cycle.",
    "compute": "Optimize rational weights by constraint generation. Enumerate Hall templates S,T up to symmetry with |S|+|T|=21 and no arc S→T. For each template, minimize charge by integral min-cost flow: each edge chooses an allowed tail, and each vertex pays successive degree-charge increments. Add each violating histogram to the weight LP. For the cycle-factor case, Yeo's criterion restricts the search to cuts deleting at most three vertices. Discard cut templates whose flow minimum is already at least 1; on the rest, require a cycle factor and cost below 1, block each Hamilton cycle found, and retain exact UNSAT traces or a non-Hamiltonian histogram. If the binomial margin fails, test exact finite-r means before abandoning the charge. A failed local selection is not an ambient counterexample."
  }
}
