{
  "action": "deepen",
  "reason": "At N=57, test the entire nine-odd-prime tier. Forcing collisions on six of ten columns is sufficient but not necessary: the pair test only needs colliding columns whose divisor is at least √G.",
  "hypothesis": {
    "idea": "For any 13×10 sign matrix with positive column weights, there are two disjoint row pairs and a set of columns carrying at least half the total weight on which each pair has constant relative sign.",
    "why": "Write G=2^e∏P_i and label the columns by B=(2^(e−2),P_1,…,P_9). With weights log B_j, a qualifying set C gives D=2∏_{j∈C}B_j. Then D²≥G, and D divides a sum or difference for each pair. The existing N=57 pair test applies without a bound on prime sizes.",
    "compute": "Search exactly for a countermodel. For each of the 2,145 ways to choose two disjoint unordered row pairs, partition the ten columns into four cells by the pairs’ relative signs. Require 2·weight(C)≤total_weight−1 for every cell, using positive integer weights: any strictly feasible real weighting can be approximated rationally and scaled to this form. Fix the first row and column positive by sign symmetry; allow repeated rows. An independently checkable UNSAT certificate excludes the tier. If SAT, report the matrix and weights: they refute this strategy, not the squares conjecture."
  }
}
