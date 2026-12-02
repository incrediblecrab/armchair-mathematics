{
  "action": "deepen",
  "reason": "Corank 4 is the first case where a long line can lie inside a proper cyclic plane. This gives a line–plane interaction absent from the corank-3 exclusion, while keeping the dual polynomial computable without enumerating the dual lattice.",
  "hypothesis": {
    "idea": "Search duals of simple coloopless rank-4 restrictions of PG(3,q) in which long lines lie in several cyclic planes of unequal sizes.",
    "why": "The only nonempty proper cyclic flats are lines and planes. The cyclic-flat chain expansion for valuative invariants therefore has just one mixed term per incidence L⊂P. Its contribution can be isolated exactly rather than inferred from a failed root separator.",
    "compute": "Write G for the gamma polynomial of the dual. Establish the expansion G=G0+Σ_L(G_L−G0)+Σ_P(G_P−G0)+Σ_{L⊂P}(G_LP−G_L−G_P+G0) using flag-count valuativity. Compute each nested model by subset-size orbits: its primal rank is min(4,|X|,2+|X\\L|,3+|X\\P|), omitting absent constraints. Cache by (n,|L|,|P|) and cross-check the expansion against direct inversion on small restrictions. Then search 12–32 point restrictions of PG(3,3) and PG(3,4), starting with unions of planes through a common line and toggling points both on and off those planes. Test realized incidence counts by exact Sturm counts; for any deficit, retain the point coordinates and independently certify H* by kernel inversion."
  }
}
