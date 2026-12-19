{
  "action": "deepen",
  "reason": "The cap test rules out fully guarded exteriors for the tested pockets. It does not rule out two unguarded patches that accept the same interface word but leave a shared vertex seeing only two colors. This gives a precise failure to search for without recovering the missing seed.",
  "hypothesis": {
    "idea": "Glue two triangulated disks along a six-vertex boundary path. Seek a pair for which every compatible pair of colorings leaves some path vertex deficient; which vertex fails may depend on the coloring.",
    "why": "Agreement on path colors is necessary but not sufficient. At each shared vertex, the relevant set is the union of the neighbor colors contributed by the two disks. Testing path vertices separately can also miss a conflict if different vertices require incompatible extensions of the same word.",
    "compute": "Start with the recorded pocket on path 0–1–2–3–4–5 and the other mixed guarded/unguarded layouts. For each half and every path word, enforce only off-path stars and retain the jointly attainable six neighbor-color masks. Include improper words; do not assume edge 0–5. Index by word, retaining coordinatewise maximal mask vectors for the existence test and allowing all alignments of unused colors. Pair halves in both path orientations, excluding gluings with duplicate off-path edges. A pair survives exactly when one aligned vector pair meets min{deg(v),3} at all six vertices using the glued degrees. If none survives, archive the facial walks, check simplicity and every bounded face, and independently count unrestricted valid maps on the glued graph."
  }
}
