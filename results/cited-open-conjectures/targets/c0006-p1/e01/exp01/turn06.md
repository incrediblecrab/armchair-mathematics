REPORT:

**No counterexample was found.** For \((k,\ell,N)=(3,10,23)\), the all-seed SAT search returned **UNSAT**: no triangle-free 24-vertex colouring without a blue \(\mathrm{NM}_{12}\) can avoid blue \(\mathrm{AP}_{10}\) after at most one adjacent-interval swap and one vertex deletion. This covers the published witness without needing its matrix. The encoding used the exact smaller entries of Tables 9 and 27; the UNSAT result was not independently proof-checked.

For \((3,11,25)\), the published 26-vertex witness was unavailable. Both independently generated substitutes failed, but the all-seed searches timed out, even with no swap. **The proposed construction is ruled out at 23 vertices and unresolved at 25.** Neither result determines the Ramsey number.

The exact blue path counts over the identity order, every adjacent-interval swap, and every single deletion were:

| Target | Order–deletion pairs per seed | First regenerated seed: min–max | Clique-filtered seed: min–max |
|---|---:|---:|---:|
| \(\mathrm{AP}_{10}\) on 23 vertices | 55,224 | 147–179,043 | 131–301,223 |
| \(\mathrm{AP}_{11}\) on 25 vertices | 76,076 | 90–90 | 926–1,188,149 |

**Best 23-vertex matrix:** the hexadecimal masks below are its red adjacency rows in order, with bit \(j\) denoting column \(j\), indexed from zero. Independently enumerating increasing triples and increasing 10-tuples in the paper’s path order gave **(red triangles, blue paths) \(=(0,131)\)**.
```text
7f0000 707c00 7f0000 747c00 77b000 763c00 74f400 75f000
75e000 75c000 9006a 1802a fa 801fa a03ca 80bd0 f95
4035 3fd e405 3ff 3ff 3ff
```

**Best 25-vertex matrix:** take consecutive blocks of sizes 12 and 13, with red edges exactly between blocks. Independent increasing-tuple enumeration gave **\((0,90)\)**. The count is unchanged by *any* reordering: a blue path must stay in one blue clique, so there are exactly \(\binom{12}{11}+\binom{13}{11}=90\) copies.
