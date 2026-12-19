{
  "action": "deepen",
  "reason": "An eight-vertex rooted block could yield a 14-vertex counterexample, beyond the reported exclusions through order 12. This reduces the search to one half of the proposed digraph and gives a way to lift criticality witnesses without enumerating the other half.",
  "hypothesis": {
    "idea": "Search for a strongly 3-connected digraph H whose only (3,3) vertex is z. Double H−z using an arc-reversed copy: add p→p′ for each p→z and q′→q for each z→q, where primes denote the copy. Require every heavy arc of H not incident with z to have a sole-crossing witness (U,S,W) with z outside S.",
    "why": "The splice preserves degrees on the first side and swaps them on the copy, so it has no (3,3) vertex. If at most one vertex is deleted per side, both sides remain strong and each three-arc matching retains a crossing. If two deletions lie on one side, the intact strong side acts as z. Each new arc is critical by deleting the other two tails in its matching. An old heavy arc’s witness lifts by placing the entire copy on z’s shore; old light arcs remain critical by degree loss.",
    "compute": "Start at |H|=8, then increase to 9 and 10. Fix z and split by |N⁺(z)∩N⁻(z)|=0,1,2,3 up to relabeling. Enforce connectivity, the unique (3,3) condition, and root-avoiding witnesses in the same completed H. For any hit, output the doubled adjacency masks, independently check strong connectivity after every deletion of at most two vertices, and give a deletion set and unreachable ordered pair for every removed arc."
  }
}
