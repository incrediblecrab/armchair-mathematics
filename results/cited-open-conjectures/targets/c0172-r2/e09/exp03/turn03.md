REPORT:

**No counterexample exists in the tested family.** All **277** eligible two-window placements other than the three supplied seeds admit a single shell coloring per placement that works for all \(2^{16}\) markings of the surviving triangles. This certifies **18,153,472 placement–marking pairs**, including placements whose rims share up to three vertices.

The filling constraint was exact: for each of the 15 rim patterns up to color renaming, I enumerated all \(4^8\) assignments to the other cuboctahedron vertices. Every nonrainbow pattern extended in 29–102 ways; the rainbow pattern `0123` had zero extensions. For each placement, the verified shell witness made every hole rim nonrainbow, made every surviving triangle rainbow, and satisfied the open-neighborhood bound at every nonport before marking. Thus any marked triangle can receive a guard of its missing color, while the fillings satisfy all ports internally.

For example, delete seam edges `01` and `12`. In the order **seam `0–7` | left `8,9` | right `8,9,a,b,c`**, the witness is **`01101232 | 13 | 01230`**. It works for all 65,536 markings.

Increasing the number of simultaneous replacements did not break this property. Across **all eligible placements with 2–10 holes**, still omitting the three seeds, **45,467 of 45,467** had a universal shell witness, certifying **83,302,376 placement–marking pairs**. The square-replacement hypothesis is exhausted on this disk; Conjecture 1.4 remains unresolved in general.
