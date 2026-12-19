REPORT:
No counterexample was found. The cyclic shared-helper hypothesis is **ruled out for polygonal sectors**, even with mixed orientations and independent face markings. The broader cross-chord family remains open, but no tested triple had successful pairwise joins and an empty unrestricted cyclic join.

| Subfamily | Exact result |
|---|---:|
| Polygonal helper sectors, either orientation independently | All 1,763,300 admissible ordered core triples passed for every marking: **205,438,750** marked triples |
| Repeated one-interior-vertex cross-chord core, markings chosen independently in each copy | All **7,579** admissible cores passed: **20,948,114** marked triples |
| Every sector contains \(z_i z_{i+1}\); any interior vertex lies in the outer pentagon | All **4,090,152,077,312** admissible ordered marked triples passed |

These counts overlap and are not counts of nonisomorphic graphs. The tests used actual open neighborhoods, including the union at \(h\), without imposing properness. The separator result had a stronger certificate: **all 16,772** admissible marked inner triples satisfied every inner demand, including those at all three \(z_i\), with \((\varphi(z_0),\varphi(z_1),\varphi(z_2))=(0,1,2)\). The outer fillings extended that same rim coloring.

**Reproducible near miss.** Label each decagon \(0,\ldots,9\) in boundary order \(h,x_i,y_i,z_i,b_i,d_i,b_{i+1},z_{i+1},y_{i+1},x_{i+1}\). Use these bounded triangles in the three successive sectors:

```text
089 078 017 127 237 357 345 567
089 078 017 127 237 347 457 567
019 129 239 389 378 367 356 345
```

With only \(h\)'s color fixed by symmetry, **zero** colorings both satisfied the untipped core and made every eligible face rainbow. Yet **all 512** subsets of the nine eligible faces gave colorable graphs when actually tipped: a tip assigned the missing fourth color can supply a color its incident core vertices previously lacked. Thus the apparent cyclic obstruction rejects a common witness, not a graph. The unrestricted mixed cross-chord census was not exhausted; these results favor Conjecture 1.4 on the tested families, not a general proof.
