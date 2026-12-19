REPORT:
**No counterexample.** Of 64 ordered shore triples, 32 were rejected for sharing an edge outside the intended spoke paths. Every remaining triple passed both bare and guarded. In all 64 valid layouts, the full join admitted exactly **24 labeled central-triangle words**: every permutation and color renaming of `012`, and no word with a repeated color. Each central edge already belongs to a guarded shore face, so its endpoints must differ even when the center is bare.

The exact counts on all 12 spoke vertices show how close the tightest joins came:

| Labeled 12-vertex traces | Bare layouts | Guarded layouts |
|---:|---:|---:|
| 24 | 6 | 6 |
| 192 | 2 | 2 |
| 240 | 12 | 12 |
| 504 | 6 | 6 |
| 600 | 6 | 6 |

The join tested the union of the incident shores’ open-neighbor color masks against each shared vertex’s **final** degree threshold. An independent SAT encoding with no properness clauses confirmed the central-word set for every layout.

For a tight example, `L+,L+,L−` has just **one spoke trace up to color renaming**. A checked coloring is `0301 1312 2323` on the three spokes, each read from the center outward. On each shore in cyclic order, the remaining colors are `032231222`, `003002000`, `023111111`, each read on vertices `8,9` followed by the guards in listed face order. Adding the central guard with color `3` preserves the witness. Thus the three-way seam mechanism is exhausted for these shores; it does not refute Conjecture 1.4.
