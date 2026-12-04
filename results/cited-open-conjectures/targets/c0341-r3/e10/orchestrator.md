{
  "action": "deepen",
  "reason": "At k=3, a four-coloring of the planar core gives a new filter for the unfinished 5–8-unit icosahedral skeletons: a profile can escape it only through a signed cycle with at least five core edges. Search for those witnesses before enumerating more hull vertices.",
  "hypothesis": {
    "idea": "Split the target palette into four terminal classes of mass 1/2 each and complementary pairs of cuts of total mass 5. Let t_e be 1 if the endpoints of e belong to different classes and 0 otherwise. Seek nonnegative cut weights y summing to 5 with 2p_e−2 ≤ t_e+Σ_D y_D δ_D(e) ≤ 2p_e on every edge.",
    "why": "Give each side of cut D mass y_D/2. Every terminal then receives mass 3 out of 7, and the displayed expression is exactly twice its endpoint-set distance. For a proper four-coloring, t_e=1 everywhere. The residual signed-cycle test then subtracts one from each chosen path length and requires total length at least 5. Since every original odd cycle has length at least 9, cycles on at most four core edges cannot violate it.",
    "compute": "Enumerate possible violating signed cycles first: on a core cycle of length s≥5, choose an odd number of odd paths and require original length L≤s+4. Intersect these witness constraints with eligibility and the existing midpoint and cut-residual screens. For survivors, try other four-class partitions that separate every unit edge, checking the cut-weight LP exactly. Failure of this restricted palette is not a counterexample: price survivors with the unrestricted terminal-mask LP and require explicit expanded-graph weights with 3W>7A before reporting a win."
  }
}
