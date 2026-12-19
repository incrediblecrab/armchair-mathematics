REPORT:

**No counterexample in either proposed family.** For \(G=C_9^5\oplus C_3^2\), \(D(G)=45\), so the test is \(N_{45}=0\) at length \(89\). Every antipodal table tested has \(N_{45}>0\) for every assignment of one tag in \(C_3^2\) per occupied cell.

**13 cells.** All \(\binom{24}{13}\binom{13}{8}=3,212,537,328\) labelled profiles with eight capacities of 8 and five of 5 have a tag-independent witness, even without requiring connected support. For each profile \(x\), the exact test found a vector \(z\) with \(0\le z_i\le\lfloor x_i/3\rfloor\), \(\sum z_i=15\), and \(Az=0\bmod 3\), where \(A\) contains the five base coordinates. Taking \(3z_i\) terms per cell gives length 45, base sum zero modulo 9, and tag sum zero regardless of the tags.

This exclusion extends to **every length-89 table on at most 14 occupied cells with capacities at most 8**. Each contains at least 21 whole triples. At 22 triples there were no profiles lacking a 15-triple witness; at 21 there were exactly 103 exceptional symmetry classes. For those classes, enumerating feasible 45-term usages and testing their residues against every tag kernel left **zero** avoiding kernels for every possible placement of the remainder deficits. This also excludes two-mark taggings in that range.

**19 cells.** The eight full cells in columns \(+e_3,+e_4\) alone force at least **624,490,496 indexed 45-term zero sums**, whatever their tags. To reproduce the count, enumerate usage vectors \(h,j\in\{0,\ldots,8\}^4\) for the two columns. Their totals must be \((18,27)\) or \((27,18)\), and opposite entries of \(h+j\) must agree modulo 9. Exactly 368 usage pairs pass. Weight each by \(\prod_i\binom8{h_i}\binom8{j_i}\) and sum over residues in each tag kernel. For tag ranks \(0,1,2\) on the four-dimensional residue space, the respective minima over \(1,40,130\) kernels were \(41,251,194,880\), \(5,771,895,808\), and \(624,490,496\). Thus none of the 12,012 specified extensions can be a counterexample.

The proposed profiles are ruled out, not merely unsuccessful samples. The unrestricted conjecture remains undecided.
