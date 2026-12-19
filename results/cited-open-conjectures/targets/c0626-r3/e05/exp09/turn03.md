REPORT:

Every lift of the specified capped cube in \(C_9^4\) has **at least 112,896 indexed 36-term zero sums**, using only the 52 terms on the face \(v_4=0\). The lifted family is therefore ruled out at \(k=4\), without using the 9-term sieve. This does not settle the conjecture for other sequences.

Number the face vertices \(0,\ldots,7\) by their binary digits, with capacities \((8,8,8,8,8,8,2,2)\). Pair \(i\) with \(7-i\) for \(0\le i<4\), and put \(s_i=h_i+h_{7-i}\pmod3\). On both vertices of pair \(i\), select a count congruent to \(w_i\pmod3\), where \(w\) ranges over the ten permutations of \((0,2,2,2)\) and \((1,1,2,2)\). These residues select 12 terms with unlifted sum \((6,6,6,0)\). Add \(3z_v\) terms at each vertex \(v=0,\ldots,5\), with \(0\le z_v\le2\) and \(\sum z_v=8\), to reach 36.

Exact enumeration gave all **27** first-three-coordinate packet sums \(\sum z_vv\bmod3\). Thus a pattern completes to a zero sum whenever \(\sum_i w_i s_{i,4}=0\bmod3\). Of the 81 scalar pair-sum assignments, 24 admitted one pattern, 54 admitted four, and 3 admitted all ten; **none admitted zero**.

For the indexed count, each completed count vector \(x\) contributes \(\prod_v\binom{\mathrm{cap}_v}{x_v}\), and distinct patterns are disjoint. Subtracting \(s_0\) from all pair sums preserves every target since \(\sum w_i=6\). Across all \(81^3=531{,}441\) normalized assignments, the exact minimum **within these ten patterns** was 112,896, attained by 5,832 assignments.
