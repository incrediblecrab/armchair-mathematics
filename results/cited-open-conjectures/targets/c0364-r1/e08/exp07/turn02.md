REPORT:

The single-gap hypothesis is **ruled out for the specified rank-nine family**. Exactly 827,816 cuts deleted one tableau \(D\) and retained three. **None of the 2,483,448 sums \(D+X\)** passed the doubled column-strictness test. No counterexample was found.

The search exhausted all 512 width vectors and 369,317 admissible skew shapes, over all ballot contents. Exactly 1,152,656 fibers contained four LR tableaux; in 1,089,235 of them the four row-count arrays were affinely independent. For each qualifying cut, the doubled test compared, for every letter \(j\), the number of lower-row entries \(\le j\) with the number of upper-row entries \(<j\) plus the doubled new gap. Every tested sum violated at least one such inequality.

For a reproducible example, take all widths one, \(\lambda_9=0\), old gaps `11111000` from top to bottom, and \(\mu=(3,2,2,2)\). Lowering the first gap to zero retains exactly `123411234`, `123141234`, and `121341234`, and deletes `112341234` (one letter per row). Adding the deleted tableau to any survivor gives aligned top rows `11` and `12`: the first column repeats `1`.

Each qualifying cut therefore supplies six distinct doubled tableaux from survivor pair sums, but no seventh from the deleted tableau. This is consistent with the binomial law; it does **not** exclude a seventh doubled tableau arising another way or settle the general conjecture.
