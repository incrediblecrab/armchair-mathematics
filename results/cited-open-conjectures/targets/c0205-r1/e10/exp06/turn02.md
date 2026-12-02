REPORT:
**None of the six two-sheet path bases gives a counterexample at \((k,n)=(3,16)\).** Across all \(6\cdot2^{21}=12,582,912\) normalized signings, 12,541,019 lifts were strongly 3-connected. Every such lift had at most **three of seven** critical heavy-arc orbits. Thus at least eight of its fourteen heavy arcs were individually removable.

| Critical heavy-arc orbits | 0 | 1 | 2 | 3 | 4–7 |
|---|---:|---:|---:|---:|---:|
| All strongly 3-connected signings | 12,381,890 | 149,191 | 9,788 | 150 | 0 |
| Strongly 3-connected signings passing the parity filter | 1,675,013 | 15,379 | 1,847 | 36 | 0 |

The parity filter left 1,693,616 signings. The exact test enumerated cuts for all 137 deletion sets \(|S|\le2\): no \(L\to R\) arc certifies failure of connectivity; a sole \(L\to R\) arc certifies its criticality in a strongly 3-connected lift.

**A lift attaining three orbits** has \(p=(1,2,3)\), \(q=(1,2,0)\), and signing \(1,250,460\). Label \(x_i=i,\ y_i=4+i\), with sheet 1 offset by 8. In lexicographic order of the 21 light base arcs, bit \(j\) of the signing, starting at bit 0, indicates a sheet change; every heavy arc preserves sheets. This lift passed all 137 connectivity checks. With \(L=\{1,4,5,7,8,10,11,14\}\) and \(R=V\setminus(L\cup S)\), the sole \(L\to R\) arc is \(4\to0\) for \(S=\{2,3\}\), \(7\to3\) for \(S=\{0,2\}\), and \(5\to2\) for \(S=\{0,3\}\). Sheet exchange gives the other three critical heavy arcs.

This excludes the specified family, not order 16 generally. The \(k\ge3\) analogue remains unresolved.
