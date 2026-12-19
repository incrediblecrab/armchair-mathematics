{
  "action": "deepen",
  "reason": "Target the unresolved k=3, order-12 profile (a,b,c;q)=(5,7,0;4). A new restriction rules out every mixed witness for one forward-arc shape and narrows the search for the others. No counterexample is currently certified.",
  "hypothesis": {
    "idea": "No strong completion of this profile makes all 11 heavy arcs critical. Test them jointly in one digraph, allowing both pure and mixed cut witnesses.",
    "why": "For a mixed witness X,S,Y, put U=X∩A and V=Y∩B. Expansion gives |N⁺(U)|+|N⁻(V)|≥6. At most |S|≤2 contributions come from internal A or B arcs. Thus all four forward arcs must contribute: each either leaves U, with distinct heads in that group, or enters V, with distinct tails in that group. None goes from U to V. Arcs sharing an endpoint must therefore belong to the same group. In particular, a P₄ component cannot belong to either group: it repeats both a head and a tail.",
    "compute": "Fix the forward arcs up to isomorphism: 4K₂, P₄+K₂, or P₃+2K₂ centered in A or B. For each shape, use shared arc variables for the 11-edge heavy tree and both internal blocks. Require a sole-crossing cut for every selected heavy arc; for mixed cuts, enumerate only component assignments satisfying the distinct-head and distinct-tail rules. Enforce connectivity by adding a cut constraint whenever a deletion check fails. For any solution, output its adjacency list, verify all 79 vertex-deletion checks, and give (X,S,Y) for each heavy arc; the other 32 arcs are critical by degree. Claim profile exclusion only if all four shapes are proved infeasible."
  }
}
