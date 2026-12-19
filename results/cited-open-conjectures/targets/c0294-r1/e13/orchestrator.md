{
  "action": "deepen",
  "reason": "At c=5, k=5, one certificate on 25 vertices could close all 91 unresolved sizes r=16–106. Test a bound that depends only on the five class counts of a cut before enumerating cycle orders.",
  "hypothesis": {
    "idea": "There is an even convex charge W on x=d⁺−10 such that every non-Hamiltonian selection costs at least 1, but 25 E[W(B−10)]<1 for B distributed as Bin(20,1/2).",
    "why": "Suppose an ordered cycle factor has an end cut A across which every backward arc y→x satisfies class(succ(y))=class(pred(x)). Write a_i=|A∩V_i|, t=|A| and M=Σa_i(5−a_i). Exactly M cross pairs are nonedges. At most M arcs are backward, since mapping their endpoints to successor and predecessor injects them into those nonedges. Hence |Σ_{v∈A} x_v|≥[t(25−t)−3M]/2. The complement has the opposite score sum, so integer equalization on each side gives a charge bound without enumerating color words.",
    "compute": "Enumerate sorted cut profiles and Hall-deficiency templates. For Hall templates, minimize charge exactly by assigning each free edge to its tail via min-cost flow. Optimize W with rational arithmetic; refine only profiles that prevent a strict binomial margin. Verify the required end-cut ordering for 25 vertices by theorem or exact certificate: the reported 20-vertex checks do not establish it. A failed charge is not a counterexample."
  }
}
