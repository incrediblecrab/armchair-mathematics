{
  "action": "deepen",
  "reason": "Both benchmarks have a dominating square, but the private-reply search excluded only a substitution subclass. There is a forced seed on at most nine vertices that tests this case without assuming anything about how the exterior graph was constructed.",
  "hypothesis": {
    "idea": "Three cops suffice in every finite connected P₆-free graph with a dominating K₂,₂, even if either shore has an internal edge.",
    "why": "Label the square cyclically 0,1,2,3. Three cops can change which square vertex is omitted in one turn by shifting along a path. A safe robber must be adjacent to exactly the omitted vertex on the square. Thus a winning start x₀ must have winning neighbors x₁,x₂,x₃ private to the other three omissions. From x₁, switching the omission to 3 forces another private neighbor y₃, possibly equal to x₃. This forces adjacent private replies across both diagonals in the same seed.",
    "compute": "Enumerate these seeds up to square symmetry, allowing both shore edges, both possibilities for y₃=x₃, and every P₆-free choice of unspecified edges. For each seed, restrict cops to marked vertices but allow every exterior robber neighborhood and transition compatible with domination and P₆-freeness. Prune if the forced start loses even in this relaxation. Otherwise branch on a required reply, including existing vertices as well as all legal new ones, and make each added vertex available to the cops. Count unresolved branches separately; certify any proposed counterexample on the actual finite graph by induced-path enumeration and the unrestricted three-cop fixed point."
  }
}
