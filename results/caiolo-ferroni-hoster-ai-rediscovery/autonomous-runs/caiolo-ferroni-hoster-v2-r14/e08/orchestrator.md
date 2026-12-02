{
  "action": "deepen",
  "reason": "The corank-3 exclusion requires a simple primal matroid. Parallel extensions leave its lattice of flats unchanged but change the dual rank and flag counts. This opens an untested regime where the corank-4 incidence method still gives an exact search.",
  "hypothesis": {
    "idea": "Search duals of nonuniform parallel extensions of the Fano matroid and its one-line relaxation. Give each of the seven points a positive integer multiplicity, allowing heavy classes to lie on one line or on competing lines.",
    "why": "In the rank-3 hypersimplex, mark a point class p if its mass exceeds 1 and a line L if its mass exceeds 2. Two marked classes force their joining line to be marked; two marked lines force a marked intersection class. A marked class and a marked line must be incident. Thus every nonempty marked incidence graph is a star, so vertex and edge corrections suffice even for arbitrarily unequal multiplicities.",
    "compute": "Enumerate multiplicity vectors up to template automorphisms with total size n≤32. Cache dual gamma polynomials G₀, Gₚ, G_L, GₚL for rank-3 models imposing no constraint, one constraint, or an incident pair; these depend only on n and the relevant class and line sizes. By the star identity and valuativity, compute Γ=G₀+Σₚ(Gₚ−G₀)+Σ_L(G_L−G₀)+Σ_{p∈L}(GₚL−Gₚ−G_L+G₀). Count negative roots of the squarefree part by exact Sturm arithmetic so repeated negative roots are not flagged. For any hit, retain the template and all seven multiplicities, independently recompute H* by Möbius and twisted-kernel inversion on dual flats grouped by class occupancies, and certify the root defect on that polynomial."
  }
}
