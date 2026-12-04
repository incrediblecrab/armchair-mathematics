{
  "action": "deepen",
  "reason": "Switch to notP. Test a K₄-free construction where the independence number is an exact optimization problem, so the search need not rely on a first-moment bound for random overlays.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Use a linear incidence system: two points share at most one block. Require that whenever four points pairwise share blocks, three of them lie in one block. Give each point a bit on each incident block; join two points when their bits disagree on a shared block. The graph is K₄-free: among the three points in one block, two agree, and they share no other block.",
    "why": "Each point specifies a partial Boolean assignment. An independent set is exactly a family of assignments with a common extension. Thus α is the maximum, over all full assignments, of the number of points matched. The counterexample search can optimize the incidence signs against this maximum. Two necessary filters are available before optimizing: α ≥ ∑ᵥ 2^(−deg_inc(v)) by averaging, and every surviving triangle must use three distinct blocks.",
    "compute": "For blocks with side sizes b₀,b₁ use the exact degree formula d=2∑ b₀b₁/n. Screen regular incidence families for which the averaging lower bound is o(n log d/d) and the host has at least n d^(2−o(1)) triangles on three distinct blocks. On surviving hosts, minimize maximum assignment depth over balanced signings. Seek either a parameterized signing with depth o(n log d/d), or a lower bound ruling out this construction; finite optima alone do not settle P."
  }
}
