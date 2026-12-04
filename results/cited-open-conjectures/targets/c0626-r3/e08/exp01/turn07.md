REPORT:

**The hypothesis is ruled out: \(s_{12}(C_4^2\oplus C_2^5)=23\).** Every 23-term sequence has an indexed 12-term zero sum. This confirms the predicted value at \(k=3\) for this group; it does not settle the unrestricted conjecture.

Appending the negative total to a hypothetical miss gives 24 terms of total sum zero. A 12-sum using the appended term would have a 12-sum complement avoiding it. A 4-sum is also impossible: tagging 15 remaining terms in \(G\oplus C_4\), whose Davenport constant is 15, supplies a zero block of length 4, 8, or 12. If it supplies 4, one more extraction suffices to assemble 12. Complementation then excludes 20.

For the exact exhaustion, each folded block was represented by its sum in \(H=G[2]\cong\mathbb F_2^7\) and its length parity. The binary kernel contains all-ones, and every kernel word has even expanded weight other than \(4,12,20\). I checked the dimension bound used in the reduction: with six prescribed disjoint equal-coordinate pairs, **no such kernel has dimension eight**. Indeed, \((1+e_2)e_4\) vanishes on the kernel; its sixth polarization is the Pfaffian of the polar form of \(e_2\), forcing rank at most four. An eight-space would therefore contain a five-dimensional seed through all-ones with weights divisible by eight. Exact Walsh inversion gave 120,288 marked six-pair placements in ten affine orbits. Testing all 8,192 quotient cosets per orbit gave **zero** admissible three-dimensional extensions.

Of the 57 sorted fibre profiles, 33 even and 21 odd profiles fold into 16 blocks with at least six pairs. Their kernel would have dimension at least eight, excluding all 54. The remaining profiles fold into 15 blocks, with kernel dimension exactly seven. Enumerating four-dimensional seeds and their three-dimensional extensions gave 199 seed-marked fold representatives for nine pairs and six singles, and 346 for one triple, seven pairs and seven singles. The endpoint tests gave:

| Fibre sizes | Fold colourings tested | Nonempty holes for every required broken set | Compatible doubling assignments |
|---|---:|---:|---:|
| \(6,6,6,6\) | 55,720 | 13,950 | 0 |
| \(3,7,7,7\) | 24,220 | 10,630 | 0 |
| \(5,5,7,7\) | 36,330 | 14,382 | 0 |

The decisive test was necessary for **every** endpoint assignment. For a chosen set of broken pairs, \(L\subseteq H\) was the set of sums that no choice of intact blocks could cancel at length \(4,12,\) or \(20\). If pair \(i\) has sum \(p_i\) and lies in fibre \(c\), switching its selected endpoint changes the sum by \(p_i+ d_c\), where \(d_c=2g\) for \(g\) in that fibre. Both choices must lie in \(L\), so \(d_c\in p_i+L+L\). Intersecting these constraints already left no compatible triple of nonzero doubles satisfying \(d_1+d_2=d_3\).

**Sharpness:** with \(e_1,e_2\) the order-four basis and \(f_1,\ldots,f_5\) the binary basis, the 22 terms \(0^{[11]}e_1^{[3]}e_2^{[3]}f_1\cdots f_5\) have exact indexed count \(F(12,0)=0\). Across all 512 possible one-term extensions of this sequence, the exact count ranged from 1 to 4,158.
