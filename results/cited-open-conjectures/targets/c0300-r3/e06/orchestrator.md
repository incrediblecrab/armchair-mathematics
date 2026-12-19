{
  "action": "deepen",
  "reason": "The forbidden-pair test does not settle whether maximum independent sets can be balanced. On a tight 24-vertex graph, the full balance test detects every fractional obstruction, not just those arising from a prescribed set of marks.",
  "hypothesis": {
    "idea": "Test whether a tight 24-vertex planar host has no distribution on its independent nine-sets giving every vertex marginal 3/8.",
    "why": "The census gap is narrow. A tight host has minimum degree at least two: if a vertex had degree at most one, deleting its closed neighborhood would leave at least 22 vertices, hence an independent nine-set extendible by that vertex. Thus connected hosts omitted by the six-spare-slot filter have exactly zero, two, or four degree-two vertices.",
    "compute": "Enumerate the missing hosts by distributing zero, two, or four subdivisions over connected planar cubic multigraphs of orders 24, 22, or 20, respectively. Allow loops and parallel edges before subdivision; retain simple triangle-free graphs with α=9. Pool these with the earlier census and test exactly whether (3/8)·1 lies in the convex hull of the nine-set incidence vectors. If not, orient and scale an integer separator a so that 8 max_{|I|=9} a(I) < 3Σa(v), then set w(v)=a(v)+1+Σ|a(u)|. This shift preserves the strict gap and makes every smaller set lighter than every nine-set. Report the edge list, w, and the exact α_w verifying 8α_w<3w(V)."
  }
}
