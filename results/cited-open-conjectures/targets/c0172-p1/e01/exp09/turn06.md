REPORT:

**No counterexample exists in the four sector families tested.** The computation certified a valid coloring for every legal cyclic word of circumference \(n\ge3\), including every power of such a word. This rules out the proposed search strategy for these families; it does not prove Conjecture 1.4 for arbitrary near-triangulations.

| Family | Rotation classes checked directly at \(n=3,4,5\) | Certificate for larger circumferences |
|---|---:|---|
| Interrupted wheel collar | 118, 591, 3366 | The seam recurrence certified every word for \(n\ge6\). |
| Diagonal or centered quadrilateral belt, optional ears | 76, —, 1560 | Uniform seam colorings covered every \(6\le n<30\) with \(4\nmid n\). Compatible blocks of lengths 6 and 7 cover every \(n\ge30\). |
| Pentagonal belt | 45, 165, 629 | Uniform colorings allowed arbitrary concatenations within each block-length pair \((5,6),(6,7),(7,9)\), and repetitions of length 4. Together these cover every \(n\ge4\). |
| Subdivided-spoke wheel | 44, 164, 628 | The seam recurrence certified every legal word for \(n\ge6\), excluding duplicate restored spokes. |

The direct checks used the assembled simple graph and verified \(\lvert\phi(N(v))\rvert\ge\min(3,\deg(v))\) at **every** vertex. Counts omit bare wheels and the quadrilateral cases already covered by the supplied \(4\mid n\) coloring. The interrupted alphabet comprised a gap, a private triangular ear on the rim edge, either one-sided triangular panel, and either diagonal or the centered panel without an outer ear. The pentagonal alphabet used all five triangulations of a panel with one extra vertex on its outer edge.

The strongest interrupted junction illustrates why local incompatibility was misleading: a right-only panel followed by a left-only panel eliminated **19 of 64** half-seam signatures on each side, leaving only **72 of 256** color-compatible row pairs. Yet every cyclic word containing a gap closed for \(n\ge6\). The recurrence joined the actual neighbor-color masks at the **final** seam degree, including at interrupted endpoints, and accumulated hub colors from the empty mask. Its all-words check intersected reachable signatures across words. A terminal signature with the starting colors and supersets of both starting masks gives genuine closure: substituting that terminal signature at the first junction preserves both neighborhood tests.

One compact positive certificate is the quadrilateral belt. With hub and all private vertices colored 0, the inner/outer seam strings `110221 / 230130` and `1023131 / 2310230` work for **every** choice of diagonals, centers, and ears in their respective blocks. Both close through the same seam transition, \((1,0)\to(1,2)\), so they concatenate in any order. The evidence here favors the conjecture, not a counterexample.
