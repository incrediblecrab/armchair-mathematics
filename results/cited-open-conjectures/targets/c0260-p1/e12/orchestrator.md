{
  "action": "deepen",
  "reason": "The cubic (1,2^7) question is settled affirmatively. For (1²,2⁴), the previous mixed-rim certificate repaired one heptagon–heptagon join by swapping colors. Test whether those repairs can be made consistently around an odd cycle of such joins.",
  "hypothesis": {
    "idea": "Use eight heptagons B₀,…,B₇ and ten pentagons A₀,…,A₉. For i=0,…,7 join Aᵢ to Bᵢ,…,Bᵢ₊₄ (indices mod 8). Join each of A₈,A₉ to B₃,…,B₇, and add the triangle B₀B₁B₂B₀. At each rim assign its joins bijectively to its vertices. The cyclic orders are the search parameters.",
    "why": "Every layout is a simple cubic graph on 106 vertices with 159 edges. The rim quotient has no perfect matching: ten independent A vertices have only eight neighbors. The triangle also makes each of B₀,B₁,B₂ participate in two heptagon–heptagon constraints, so fixing one join can affect another.",
    "compute": "Prioritize layouts by the three cyclic distances between triangle ports (each 1, 2, or 3). Test all joins colored 0 as a screen; on failure, immediately solve the unrestricted six-color instance. Reuse successful colorings across layouts: freeze the two rim-edge colors and join color at each slot. Rewiring preserves the coloring whenever paired slots agree on join color and their incident strong rim-color sets are disjoint. A counterexample requires explicit cyclic orders and a checkable unrestricted UNSAT proof; failure of the screen does not count."
  }
}
