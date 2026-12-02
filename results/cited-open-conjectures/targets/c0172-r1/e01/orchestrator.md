{
  "action": "team",
  "reason": "Start with three complementary searches: small embeddings, forced inequalities, and larger graphs assembled along short boundaries. None requires the coloring to be proper.",
  "hypothesis": {
    "idea": "Degree-2 and degree-3 vertices may force a graph of color inequalities that needs five colors. Even if those inequalities are 4-colorable, they may leave a higher-degree vertex unable to see a third color.",
    "why": "At degree 2 or 3, the condition is exactly that every pair of neighbors has different colors. Thus a non-4-colorable graph of forced inequalities is already a certificate; no assumption about adjacent vertices is needed.",
    "compute": "In parallel: (1) enumerate small near-triangulations and test the exact neighborhood condition, including examples with cut vertices; (2) search triangulated strips and wheels with boundary ears for non-4-colorable forced-inequality graphs; (3) compose triangular-disk patches, retaining boundary colors and the sets of colors each boundary vertex sees so far. For any failure, output the plane embedding and an independently checkable coloring obstruction."
  }
}
