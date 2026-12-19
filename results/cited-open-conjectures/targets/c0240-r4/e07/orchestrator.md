{
  "action": "deepen",
  "reason": "Test whether two parity classes can beat the bound even when neither class beats it alone. The key statistic is neighborhood size, not just family size, and it can be optimized exactly by min-cut.",
  "hypothesis": {
    "idea": "For some B in H=Z/mZ, with b=|B|, there is a B-translate-intersecting family I whose incompatible neighborhood N satisfies |N|<(2^b−1)|I|. Here N consists of all T incompatible with at least one member of I.",
    "why": "Take B′=2B in Z/(2m) and identify each subset with its even and odd parts in H. Let C be the states outside I∪N. Accept a set if its even part is in I, or if its even part is in C and its odd part contains B. Two sets accepted by the second rule share B′+1; every other pair shares an even translate by the definitions of I and C. The exact excess over the principal size is 2^(m−b)((2^b−1)|I|−|N|), so any strict neighborhood deficit certifies a counterexample.",
    "compute": "Prioritize small bases without a known global partition into incompatible cliques of size 2^b. Group local states S by profile {t:B+t⊆S}, weighted by multiplicity; incompatibility is profile disjointness. Within each intersecting template, optimize over all subfamilies I by min-cut: give left profiles profit (2^b−1) times their weight, right profiles cost their weight, and force selection of every disjoint right neighbor of a selected left profile. Start with principal templates and nonprincipal ties; enumerate all maximal intersecting templates where feasible. For any positive optimum, retain m, B and the selected profiles, then independently recount I and N and verify the doubled-family size."
  }
}
