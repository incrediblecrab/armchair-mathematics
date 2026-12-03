REPORT:

**No counterexample in this family.** All **126,562,304** disk–marking pairs admitted at least one of the 32 normalized left seam words. This rules out the hypothesis for the fixed left shore and octagonal right boundary, not for near-triangulations in general.

| Hub pattern | Admissible seam-labeled disks | Markings tested | Uncovered | Markings with exactly one surviving word |
|---|---:|---:|---:|---:|
| One edge plus an isolated hub | 13,266 | 54,337,536 | 0 | 4,039,064 |
| Three-vertex path | 10,549 | 43,208,704 | 0 | 1,988,084 |
| Triangle | 7,084 | 29,016,064 | 0 | 1,633,286 |

The enumeration found 5,237 degree-eight vertex deletions across all 7,595 twelve-vertex sphere triangulations. It tested all 16 seam orientations per deletion, rejected shared chords, and deduplicated with seam labels fixed. For each retained disk, all \(32\times64\) seam-word and hub assignments were checked against all 4,096 markings. An assignment covers a marking exactly when every marked face is rainbow and every hub deficient in its **full open core neighborhood** touches a marked face. Giving each guard its face’s missing color then supplies a third neighbor color at all three corners; the left shore already satisfies the seam.

**The lower bound of one surviving word is sharp.** Each of the 32 words occurred as the sole survivor for some path marking and some triangle marking; 31 did so for the one-edge pattern. For an explicit triangle example, use right-local hubs `8,9,a`, bounded faces `012 023 034 045 056 068 078 679 689 78a 79a 89a`, and mark only `012 034 056`. Against the specified left shore, unrestricted SAT on the final open neighborhoods found exactly the 24 palette permutations of `01213232` on the seam. A witness uses that normalized word, left-private colors `33`, right-hub colors `133`, and the missing fourth color on each guard.
