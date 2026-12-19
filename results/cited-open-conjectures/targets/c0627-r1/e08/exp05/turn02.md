REPORT:

**No counterexample: all 25,740 cap placements admit a 96-term zero sum using no bridges.** This rules out all 843,448,320 placement/odd-height combinations, regardless of how the five bridge heights are chosen. The hypothesis is dead for this family; the general conjecture remains undecided.

The certificate consists of four multiplicity profiles. Read each in cell order \(00,01,02,10,11,12,20,21,22;\ 33,34,43,44\), with all bridge counts zero. Each profile has length 96, and its six coordinate sums are divisible by 16.

| Profile | Coordinate sums |
|---|---|
| `7 7 7 11 5 11 10 7 10; 4 7 4 6` | `48 48 64 32 80 112` |
| `11 8 11 7 4 7 6 6 6; 11 7 5 7` | `48 48 48 32 80 128` |
| `6 11 6 7 11 7 7 11 7; 1 8 7 7` | `48 48 64 48 80 128` |
| `11 4 11 7 8 7 6 10 6; 5 1 11 9` | `48 48 64 32 64 96` |

Every entry is at most 11. For **all 78 choices** of the two cap-7 cells, at least one profile uses at most 7 in both cells. Thus a profile fits even after rounding every 15 down to 11. The old margins forced bridge traffic; these profiles show that a zero sum does not require those margins.

With the original caps \(M\), the four distinct profiles contribute \(\sum_X\prod_i\binom{M_i}{X_i}\) indexed subsequences. The exact minimum of this subtotal over the 25,740 placements is **90,036,098,722,101,932,165,390,625**. This is a uniform lower bound on \(N_{96}\), not the full count.
