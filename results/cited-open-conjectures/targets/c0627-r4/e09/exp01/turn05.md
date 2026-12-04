REPORT:

**No placement survived the opposite-reserve test.** At \((q,r,k)=(9,4,4)\), every remaining thirteen-carrier profile with \(W=14\) or \(15\) admits a pair certifying a 36- or nine-term zero sum for every lift. By the nine-term reduction and the earlier exclusions, a length-68 counterexample would need **at least fourteen distinct points of \(C_9^4\)**. This supports Conjecture 1.1 in the tested family; it does not settle it generally.

I computed each \(\Sigma_m\) by indexed token-subset recurrence. For each opposite relation pair with reserve lengths \(3j,3k\) and support sum \(v\), the exact certificate was
\[
H_j\cap(-v-H_k)=\varnothing,\qquad H_j=\mathbb F_3^4\setminus F(j).
\]
The census used one representative per unweighted affine cap orbit, with labeled choices of doubled residues. Lower-dimensional profiles all had \(0\in\Sigma_{12}\). The dimension-four results were:

| \(W\) | Profiles missing a twelve-token zero | Active-reserve patterns tested | Patterns needing another carrier | Final misses |
|---|---:|---:|---:|---:|
| 14 | 127,837 | 127,837 | 1 | 0 |
| 15 | 29,395 | 135,008 | 720 | 0 |

At \(W=14\), the sole unresolved active pattern passed for **all 81** choices of the next residue. At \(W=15\), 759 profiles had non-full \(\Sigma_{10}\); these supplied the 135,008 patterns after choosing which active carriers retained two reserves. Of the 720 patterns needing extension, 243 had nine active residues and passed after one additional carrier; the other 477 passed after at most two. Extensions allowed repeated residues.

The remaining **28,636** twelve-token misses at \(W=15\) had full \(\Sigma_{10}\). Here a six-reserve choice of residue sum zero suffices, since \(F(2)\) is full. Among ten fully reserved carriers, a zero-sum triple or two disjoint equal-sum pairs give such a choice directly. Absent both, the distinct residues have distinct pair directions; ten distinct residues would require 45 directions, but only 40 exist. The only remaining case is nine distinct residues with one repeated. Fixing an affine frame left exactly **90** nine-residue supports to check. Every one had **288 indexed six-term residue-zero choices** using just the two reserves on each of nine representative carriers. No particular lift was assumed.
