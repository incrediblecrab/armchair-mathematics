{
  "action": "deepen",
  "reason": "Vertex minimality gives an exact constraint for every deletion set, not just a degree bound. Singleton deletions force a directed cycle of vertices that miss the desired inequality by exactly one.",
  "direction": "P",
  "hypothesis": {
    "idea": "Assume a counterexample G of minimum order. Write A(v) and B(v) for its first and second neighborhoods and g(v)=|A(v)|−|B(v)|. For every nonempty proper S, some v outside S satisfies |A(v)∩S| ≥ g(v)+|B(v)∩S|+L(v,S), where L counts vertices of B(v) outside S for which every two-step path from v has its intermediate vertex in S.",
    "why": "Take a witness in G−S and subtract the neighborhood counts exactly. For S={x}, the bound forces v→x, g(v)=1 and L(v,{x})=0. Choosing one such predecessor for each x and iterating gives a directed cycle of gap-one vertices. The open step is to exploit deletion of several vertices together, when individually redundant intermediates can cease to be redundant.",
    "compute": "Formalize the deletion inequality and cycle lemma first. Then test deletions of consecutive blocks of a shortest such cycle, tracking which vertices outside each block can witness the inequality and which second neighbors lose all intermediates."
  }
}
