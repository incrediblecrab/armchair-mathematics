{
  "action": "deepen",
  "reason": "The remaining five-vertex shape is a dominating star. Its connected leaf complement gives a leaf with at least two nonneighbors. Guarding that leaf and the center forces a residual hole with strong restrictions on how those nonneighbors can meet it.",
  "hypothesis": {
    "idea": "Every connected P₆-free graph with a dominating 1+4 biclique and connected leaf complement is three-cop-win. Root the search at a leaf i of maximum complement degree and the center s.",
    "why": "With cops fixed at s and i, a losing opening requires a component of G−N[{s,i}] that one mobile cop cannot clear. Since connected chordal graphs are cop-win, that component contains an induced C₄, C₅ or C₆. For each leaf j nonadjacent to i, either j misses the hole or its neighbors cover every hole edge: otherwise, at the start of a run of two missed vertices, consecutive hole vertices x,y,z give the induced P₆ i,s,j,x,y,z. The same obstruction applies to every induced x,y,z in the residual component with j adjacent only to x.",
    "compute": "Enumerate the six connected four-vertex leaf complements, inequivalent maximum-degree roots, and hole contact masks satisfying domination and the edge-cover restriction. Add a private witness for each leaf, allowing hole vertices to serve as witnesses; require none for the center. Apply named-cop attractor elimination and branch on forced replies that must coexist. If a seed survives, enforce the residual-hole requirement for another leaf in the same graph. Promote only an explicit finite completion with exact induced-P₆ exclusion and nonempty unrestricted three-cop evasion sets for every opening."
  }
}
