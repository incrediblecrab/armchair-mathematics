{
  "action": "deepen",
  "reason": "The pentagonal bipyramid’s unit-weight census leaves open whether nonuniform weights give a violation. An exact coloring test needs only 128 variables, regardless of subdivision lengths, so this gap can be tested exhaustively for k=2 before moving to k=3.",
  "hypothesis": {
    "idea": "Some subdivision of the pentagonal bipyramid meets the odd-girth bound but has incompatible color requirements on its seven branch vertices.",
    "why": "Put q=2k+1. Give each branch subset S a nonnegative rational palette mass x_S, with total mass q and mass k at each vertex. Let D_uv be the mass of subsets containing exactly one of u,v. A path of length L extends the endpoint palettes exactly when D_uv≤L for even L, or q−D_uv≤L for odd L: every two steps can exchange up to one unit of palette mass. Clearing denominators gives actual color sets, and distinct path interiors extend independently. Thus LP feasibility tests the fractional bound itself, not just (q:k)-colorability.",
    "compute": "Enumerate edge-parity patterns up to bipyramid symmetry, starting each edge at length 1 or 2. Prune feasible LP states: adding two to any length preserves feasibility. At an infeasible state with a short odd cycle, branch by lengthening each edge of that cycle by two in turn; every admissible descendant must take at least one such step. Memoize states. Cap even lengths at 2k and odd lengths at 2k+1: the palette constraint is then vacuous, and an odd cycle through a capped edge has length at least 2k+3 because the core is simple. At any admissible infeasible state, output the edge lengths and extract integer vertex weights on the expanded graph; compute the exact maximum independent-set weight M and verify kW>(2k+1)M."
  }
}
