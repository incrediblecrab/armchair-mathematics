{
  "action": "swarm",
  "reason": "The Ando–Lin bound gives s⁺ ≤ 2m(1−1/χ), so Turán’s theorem proves (3) whenever χ=ω. A counterexample must therefore have χ>ω and, since s⁺≤2m, must satisfy 2m>n²(1−1/ω)². These filters focus the search without assuming the graph is regular.",
  "hypothesis": {
    "idea": "Search nonuniform independent-set blow-ups of small graphs with χ>ω, especially those containing a maximum clique on which the blow-up can concentrate.",
    "why": "Equal weights on a maximum clique and zero weights elsewhere give a balanced complete multipartite graph, an exact equality case. Giving small positive weights to the other vertices preserves ω and can introduce additional positive eigenvalues. The question is whether their squared contribution exceeds the loss from the leading eigenvalue.",
    "compute": "In parallel, enumerate small graphs passing the filters; optimize blow-up weights on triangle-free odd-cycle cores; and test odd antiholes and joins of odd cycles with cliques. For positive integer part sizes t_i, the nonzero adjacency spectrum is exactly that of Q=A(core)diag(t_i), and ω is unchanged. For any apparent violation, give the core, integer sizes and clique certificate, then isolate the positive roots of det(xI−Q) with exact rational intervals until their squared sum is certified greater than (Σt_i)²(1−1/ω)²."
  }
}
