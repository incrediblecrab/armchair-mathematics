{
  "action": "swarm",
  "reason": "It suffices to search maximal point stabilizers: enlarging a stabilizer can only decrease the derangement proportion, and every proper subgroup of a simple group gives a faithful coset action.",
  "hypothesis": {
    "idea": "Search tabulated primitive actions first, while independently testing small-field classical groups on lines and quadratic forms beyond the tables.",
    "why": "The table search can certify a sporadic or low-rank exception immediately. The family searches address the main gap in that approach: a first failure at larger dimension.",
    "compute": "For each explicit pair (G,M), determine which G-classes miss M, using a verified subgroup class fusion or the zeros of the coset permutation character. Sum their class sizes to obtain D and test the strict integer inequality 325D < 89|G|. Retain the class labels and sizes for any hit; use near misses only to prioritize further searches."
  }
}
