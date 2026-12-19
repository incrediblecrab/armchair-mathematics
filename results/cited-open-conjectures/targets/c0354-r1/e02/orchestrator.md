{
  "action": "deepen",
  "reason": "The previous searches restricted the shape of the family. Simultaneous left-shifting preserves both constraints and gives an exact search over all families that is especially small when n−p−q is small.",
  "hypothesis": {
    "idea": "Search for a shifted family whose pairs use different prefix cuts to certify compatibility. This allows gains from three or more constructions without choosing the constructions or ranking outsiders in advance.",
    "why": "Let D(A,B)=max_{0≤i≤n}(|A∩[i]|+|B∩[i]|−i). By prefix matching, D is the minimum intersection of A with any left-shift of B: each element b of B must be assigned a distinct position ≤b, and D is the maximum prefix shortage of positions outside A. Applying the same argument to complements in reverse order gives minimum common zeros D+n−|A|−|B|. Thus every pair in a shifted feasible family satisfies D≥max(p,q+|A|+|B|−n). Conversely, this inequality certifies both constraints for the actual pair. The resulting maximum-clique problem is exact.",
    "compute": "Discard vertices failing the pair test with themselves. At rank k from p to n−q, the reflection principle gives exactly binom(n,min(k−p,n−q−k)) surviving strings, so prioritize instances by this known graph size. Start with slack n−p−q=4 through 9, including asymmetric p,q. Use the exact product benchmark P and search for a clique of size P+1. For any hit, export its bitstrings and independently check every intersection and union, including self-pairs, against P recomputed over every split. Count only completed infeasibility searches as exclusions."
  }
}
