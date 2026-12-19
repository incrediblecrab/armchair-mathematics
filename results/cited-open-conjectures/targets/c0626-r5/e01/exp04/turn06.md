REPORT:

**No counterexample was found.** Every lifted-cube sequence of length \(6q-1\) has a \(3q\)-term zero sum for \(q=4,8,16,32\), even with arbitrary mixed labels at every vertex. The five-vertex and one-label-per-vertex restrictions are ruled out for **every** dyadic \(q\ge4\). A surviving candidate in this family would therefore need \(q\ge64\), at least six occupied vertices, and mixed labels.

Here \(D(C_q^3\oplus C_2^2)=1+3(q-1)+2=3q\), so \(6q-1\) is exactly the conjectured threshold at \(k=3\). A \(q\)-term zero sum at this length forces a \(3q\)-term zero sum: after removing it, apply Lemma 2.1 to \(4q-1\) remaining terms. This gives a \(q\)-, \(2q\)-, or \(3q\)-term zero sum; only the first case needs a second application. Also, \(q+2\) copies above one vertex force a \(q\)-term zero sum: remove equal-label pairs down to six labels, then take four of those six with XOR zero. All \(4^6=4096\) six-label strings passed that check. Thus an avoiding row has size at most \(q+1\), which already excludes five vertices for \(q\ge8\).

| \(q\) | Exact mixed-label exclusion |
|---:|---|
| 4 | All 113,688 capped row-size profiles, in 2,716 symmetry orbits. None of the 3,876,319 normalized first-label-bit systems admitted a second bit avoiding both lengths 4 and 12. |
| 8 | 3,192 projected count vectors; the full label-feasibility exclusion was UNSAT. |
| 16 | 26,040 projected count vectors; exact witness clauses gave UNSAT. |
| 32 | 278,328 projected count vectors; exact witness clauses gave UNSAT. |

For \(q\ge8\), the test used the attainable label XORs for **each** selection size at each vertex, not just even selections. That distinction mattered: one \(q=8\) table resisted every selection taking an even number at each vertex, yet its exact indexed counts were \(N_8=0\) and **\(N_{24}=133{,}442{,}584\)**. In binary vertex order \(0,\ldots,7\), its label multisets were \((2^7,\;1\,3^7,\;3^7,\;3,\;3,\;3^7,\;1\,3^7,\;1\,2^7)\), with superscripts denoting multiplicity.

The all-exponent one-label exclusion used doubling, not extrapolation. At \(q=2h\), pairing identical copies leaves at least \(6h-4\) pairs, with capacity at most \(h-1\) per vertex in a putative avoider. The projected computation bounded the length avoiding a \(3h\)-term zero sum by \(6h-6\) for every dyadic \(h\ge4\): at \(h=4\) there were three avoiding profile orbits of length at least \(6h-7\); of their 29 doubled-and-rounded children, 26 had witnesses that extend under further doubling, and the other three reproduced the original shapes. A projected witness lifts using complete pairs, canceling all labels.

These results favor the conjectured threshold **within the tested family**. They do not settle larger mixed-label cubes or the conjecture for unrestricted sequences.
