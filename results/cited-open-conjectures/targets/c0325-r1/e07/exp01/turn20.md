REPORT:

**No counterexample was found.** The exact searches exclude every all-unsafe real configuration of types \((1,7,11)\) and \((1,8,10)\). For \((1,9,9)\), **3,968 pairs of one-color incidence structures remain unresolved**. The hypothesis is supported for the first two types, but not decided for all three.

| Type | Profiles after averaged Melchior | After averaged Hirzebruch as well | After correcting for long lines | Incidence-structure pairs still unresolved |
|---|---:|---:|---:|---:|
| \((1,7,11)\) | 7,364 | 2,068 | **0** | **0** |
| \((1,8,10)\) | 75,585 | 31,586 | 4,301 | **0** |
| \((1,9,9)\) | 77,265 | 30,858 | 8,260 | **3,968** |

The profile counts require the singleton \(p\) to be unsafe and count equal-size colors up to exchange. The averages used exact binomial sums, not random samples. The decisive correction for \((1,7,11)\) was to retain samples with an exceptionally long line: an \(N\)-point sample has at most one line containing \(h>(N+1)/2\) points. Enumerating line profiles on the \(N-h\) exterior points gives a lower bound for that sample’s incidence score without applying Melchior or Hirzebruch outside its hypotheses.

For **\((1,8,10)\)**, incidence and owner-capacity checks left **2,800** pairs. Of these, **2,394** had six red points on a line \(L\) through \(p\). Taking the line through the two exterior red points as infinity gave three exhaustive cases according as it met \(L\) at an unmarked point, a red point, or \(p\). Exact gap-product contradictions or incompatible determinant signs eliminated all three. Of the remaining **406** pairs, **295** had no abstract incidence cover. The last **111** gave **389** branches up to symmetry: **279** were incidence-UNSAT, and all **110** others were UNSAT after imposing the necessary orders of the affine points by \(y-sx\) at the marked slopes. These exclusions cover *every* owner assignment, not just the first cover found.

For **\((1,9,9)\)**, owner-capacity checks left **21,372** pairs. The coordinate search excluded all **14,233** with seven same-color points on a line through \(p\). Of the other **7,139**, the unit-weight incidence bound removed one; testing a specified subset of one color and its complement against the same possible split of opposite-color owners reduced **7,138** to **3,968**. None of those survivors is a certified real realization.

Using the safe-deletion result through 18 hyperplanes reported in the research log, the first two exclusions give a base with **both** the required rank polynomial and the lattice property for those types. No realized arrangement failed the base test; the unrestricted question remains open.
