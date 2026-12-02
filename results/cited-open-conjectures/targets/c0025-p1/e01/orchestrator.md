{
  "action": "swarm",
  "reason": "It suffices to search maximal point stabilizers: if H ≤ M < G, every derangement on G/M is also a derangement on G/H. This gives an exhaustive search for each simple group whose maximal subgroups and class fusions are known.",
  "hypothesis": {
    "idea": "Search for a maximal subgroup M meeting conjugacy classes of total size greater than 236|G|/325. In parallel, identify the paper's benchmark action, scan available character tables, and examine nearby members of the benchmark family beyond the tabulated range.",
    "why": "The strict threshold is exactly equivalent to a counterexample: an element fixes a coset of M if and only if its conjugacy class meets M. Reproducing the benchmark also checks that the search distinguishes equality from failure.",
    "compute": "For each verified fusion M → G, sum the sizes of the G-classes absent from its image to obtain D. Flag only 325D < 89|G|. For each hit, record G, M, and the omitted class sizes; independently check that these are exactly the classes where the coset permutation character vanishes."
  }
}
