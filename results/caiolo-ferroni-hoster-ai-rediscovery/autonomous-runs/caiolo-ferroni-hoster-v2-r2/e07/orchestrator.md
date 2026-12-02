{
  "action": "team",
  "reason": "The rank-four dual test leaves three distinct gaps: longer flags, nontrivial parallel classes in the matroid being dualized, and families where rank and corank grow together. Each admits an exact search without enumerating every flat.",
  "hypothesis": {
    "idea": "Test (1) duals of simple rank-five matroids, (2) duals of rank-three matroids with unequal parallel-class sizes, and (3) graphic matroids of unbalanced complete multipartite graphs.",
    "why": "In (1), hyperplanes through a fixed plane partition its complement, extending the rank-four separator test. In (2), a maximal flag starts with an entire parallel class, so the simple rank-three exclusion does not apply. In (3), contracting a connected block of two or more vertices makes it universal, allowing exact recursion even when both rank and corank are large.",
    "compute": "For (1), derive flag weights W(a,b,c) for line, plane and hyperplane sizes. At fixed line–plane incidence minimize and maximize the separator sum over partitions λ of n−b, taking c=b+λ_i. For (2), derive point–line flag weights and search unequal multiplicities on explicit line systems, comparing concentration on one line against the same multiplicities on noncollinear points. For (3), compute CH*=A by counting connected partitions by surviving singleton populations and number of contracted blocks; sweep K_{a,b} and K_{a,b,c} from balanced to highly unequal parts. A failed separator is only a search lead: report a counterexample only for an explicit matroid with a definition-level polynomial and an exact square-free Sturm certificate."
  }
}
