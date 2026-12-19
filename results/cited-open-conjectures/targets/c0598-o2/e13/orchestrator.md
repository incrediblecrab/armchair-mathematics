{
  "action": "deepen",
  "reason": "An order-independent exclusion at maximum degree 10 would close the last order-26 branch, (10,15), without a census of 15-vertex cores. The guard-release argument forces a labeled induced six-cycle that can reduce the 210-signature search.",
  "hypothesis": {
    "idea": "No degree-10 local configuration lets the same robber position r survive every guard release when escape replies must coexist in one graph.",
    "why": "Fix a∈B. After the cops move to (x,i,a), a safe reply y∈Y is adjacent to v and r but to none of x,i,a. Thus v,x,i,a,r,y induce a C₆. Any other vertex seeing exactly one cycle vertex, or exactly two consecutive cycle vertices, creates an induced P₆. This filters both local neighborhoods and proposed escape replies.",
    "compute": "Anchor that cycle and enumerate the 210 signatures, retaining cases with deg(r)<10. For each configuration surviving the same-r tests, restrict cop moves to the displayed patch and grant the robber a win on a safe step outside it. Require all such steps used by a strategy to draw from one shared set of outside adjacency rows: reuse a row across branches, charge each distinct row against residual degrees, and require a P₆-free realization on the patch plus row representatives. Test the resulting evasion fixed point at ((v,x,i),r). Record replayable exclusions; a surviving patch is a constraint for graph assembly, not a counterexample."
  }
}
