REPORT:

**No counterexample.** The five-block switch \(ABACB\) versus \(BABCA\) gives different stable principal specializations for all **38,125,658** choices with \(4\le m\le7\), distinct rooted types \(A,B\) of order \(m\), and rooted \(C\) of order \(2m\). Swapping \(A,B\) only exchanges the two trees, so each unordered pair was tested once.

| \(m\) | \(\{A,B\}\) pairs | \(C\) types | Comparisons | Modular ties | Product of nonzero squared differences mod \(10{,}000{,}019\) |
|---:|---:|---:|---:|---:|---:|
| 4 | 6 | 115 | 690 | 0 | 8,337,675 |
| 5 | 36 | 719 | 25,884 | 0 | 2,549,292 |
| 6 | 190 | 4,766 | 905,540 | 0 | 20,911 |
| 7 | 1,128 | 32,973 | 37,193,544 | 3 | 9,434,939 |

Inclusion–exclusion on the four edges joining consecutive roots verified the stated determinant identity symbolically. I evaluated the determinant without dividing by any of its factors, at \(q=3\) modulo \(10{,}000{,}019\). Every \(1-3^j\) for \(1\le j\le42\) was invertible, so each nonzero difference certifies inequality of the stable specializations.

The three modular ties also separated by **exact proper-coloring counts**. Listed by their common modular residue, their first unequal coefficients were:

| Common residue | First unequal weight \(w\) | \([q^w]S_{ABACB}\) | \([q^w]S_{BABCA}\) |
|---:|---:|---:|---:|
| 5,802,914 | 21 | 62 | 68 |
| 3,266,714 | 20 | 1 | 4 |
| 2,739,227 | 19 | 2 | 1 |

These are stable coefficients: no coloring of weight \(w\) can use a color above \(w\). The switch is therefore ruled out throughout the proposed range. This supports Conjecture 2.11 on these comparisons, but does not settle it for larger gadgets or other trees.
