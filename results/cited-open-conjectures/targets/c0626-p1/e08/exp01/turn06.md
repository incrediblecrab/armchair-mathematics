REPORT:

**No counterexample exists in the ten-pair, nine-singleton family. The exact minimum is \(N_{15}=1\).** The search covered every \(S=U^2W\) in \(C_3^7\) with \(|U|=10\) and nine distinct terms in \(W\), allowing repetitions in \(U\) and overlap with \(W\). Here \(D(C_3^7)=15\), so \(k=5\) and length \(29\) are exactly the conjectured threshold case.

| Affine dimension of \(U\) | Core orbits surviving initial tests | Result for nine singletons |
|---|---:|---|
| 0–3 | 0 | Already excluded by the core. |
| 4 | 1 | Every core sum layer from 6 through 14 was full in its span. A nonempty zero-sum subset in the quotient \(C_3^3\) therefore completed to 15. |
| 5 | 21 | All \(21\cdot24{,}310\) core–quotient-profile cases failed the layer-size bound. |
| 6 | 108 | Of \(108\cdot55\) cases, 14 survived, all on one core. Up to quotient sign these gave eight profiles and 340 normalized total-sum cases. Layer bounds excluded 334; disjoint-subset tests excluded the last six. |
| 7 | 51 | Of 31,508 core–total choices with \(h\notin R_{14}\), 737 survived the initial layer bounds. None survived disjoint-subset sum consistency. |

The core enumeration fixed an affine basis, enumerated the remaining columns in barycentric coordinates, and identified equivalent cores by basis exchanges and permutations. It rejected a core containing a 15-zero or disjoint zero blocks of lengths \(3,3\) or \(3,6\). The latter rejection is valid because the blocks realize every multiple of three up to their total, initially 6 or 9. While that total is below 15, at least 17 terms remain. Lifting 17 terms to \(C_3^8\) gives another block of length \(3,6,9,12\), or \(15\), which either completes 15 or extends the interval.

For the singleton tests, a \(j\)-subset sum \(b\) had to satisfy **both** \(-b\notin R_{15-j}\) and \(h-b\notin R_{14-j}\), where \(R_i\) is the \(i\)-term sumset of \(U^2\) and \(h=\sigma(S)\). Complementation covers \(j>4\). The consistency test did not assume all subset sums distinct: among \(m\) remaining distinct singletons, their \(t\)-subsets give at least \(\max(m-t+1,t+1)\) distinct sums for \(0<t<m\), by fixing \(t-1\) terms or omitting one of \(t+1\). In the final dimension-six cases, separate copies of \(U\) supplied disjoint completions to forbidden blocks.

**Sharp example.** For the standard basis \(e_1,\ldots,e_7\), take
\[
U=0^{[7]}e_1e_2e_3,\qquad
W=\{0\}\cup\{e_i,e_i+e_1:4\le i\le7\}.
\]
Summing the indexed pair coefficients over all 512 subsets of \(W\) gave \(N_{15}=1\). This is also directly checkable: coordinates 4–7 forbid selecting any nonzero singleton, after which each of \(e_1,e_2,e_3\) occurs only twice. The unique witness selects all 15 indexed zeros.

The hypothesis is exhausted. Combined with the earlier reported exclusions, a counterexample at this group and multiplier would need **at least eleven odd multiplicities**. This supports the conjecture in the tested family, not in general.
